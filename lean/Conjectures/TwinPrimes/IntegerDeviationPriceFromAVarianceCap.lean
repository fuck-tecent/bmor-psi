import Mathlib

theorem Conjectures.TwinPrimes.IntegerDeviationPriceFromAVarianceCap : (by
  classical
  exact
    ∀ μ : ℝ, 0 < μ →
    let laws := fun p : ℕ → ℝ => (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i : ℕ => p i*i) μ ∧
     Summable (fun i : ℕ => p i*(i:ℝ)^2)
    let V := fun p : ℕ → ℝ => ∑' i : ℕ, p i*((i:ℝ)-μ)^2
    let D := fun p : ℕ → ℝ => (∑' i : ℕ, p i*|(i:ℝ)-μ|)/2
    let t := μ-⌊μ⌋₊
    let step := fun z : ℕ × ℕ => if 0 < z.1 ∧ 2*μ ≤ (z.1:ℝ)+z.2 then (z.1-1,z.2) else (z.1,z.2+1)
    let W := fun z : ℕ × ℕ => (μ-z.1)*((z.2:ℝ)-μ)
    let E := fun z : ℕ × ℕ => W z/((z.2:ℝ)-z.1)
    let Z := fun v => {x | ∃ p, laws p ∧ V p ≤ v ∧ D p=x}
    (∀ v : ℝ, ((Z v).Nonempty ↔ t*(1-t) ≤ v) ∧ (t*(1-t) ≤ v →
     IsLeast (Z v) (t*(1-t)) ∧
     (∀ p, laws p → V p ≤ v → (D p=t*(1-t) ↔ (∀ i, 0 < p i → i=⌊μ⌋₊ ∨ i=⌈μ⌉₊))) ∧
     ∃ n : ℕ,
     let z := (step^[n]) (⌊μ⌋₊,⌊μ⌋₊+1)
     let y := step z
     let a := (y.1:ℝ)
     let b := (z.2:ℝ)
     let Q := fun x : ℝ => if y.1 < z.1 then μ-x+(b-μ)*(x-a)*(x-a-1)/((b-a)*(b-a-1))
                           else (μ-a)*(x-b)*(x-b-1)/((b-a)*(b-a+1))
     let M := E z+(v-W z)*(E y-E z)/(W y-W z)
     W z ≤ v ∧ v ≤ W y ∧ W z < W y ∧ IsGreatest (Z v) M ∧
     ∀ p, laws p → V p ≤ v → (D p=M ↔ (V p=v ∧ ∀ i, 0 < p i → Q i=0 ∨ Q i=μ-i)))) ∧
    let j := (⌊1+4*μ⌋₊:ℝ)
    let U := (2*j*μ-4*μ^2)/(j*(j+1))
    let ok := fun p => laws p ∧ (∑' i : ℕ, p i*(i:ℝ)*((i:ℝ)-1)) ≤ 4*μ^2
    (∃ p, ok p ∧ p 0=1-U ∧ D p=μ*(1-U)) ∧ ∀ p, ok p → p 0 ≤ 1-U ∧ D p ≤ μ*(1-U)) := by
  classical
  intro μ hμ laws V D t step W E Z
  let m := ⌊μ⌋₊
  let H : ℝ → ℝ := fun x => max (μ-x) 0
  have hm : (m : ℝ) ≤ μ := Nat.floor_le hμ.le
  have hm' : μ < (m : ℝ)+1 := Nat.lt_floor_add_one μ
  have ht : t = μ-(m : ℝ) := rfl
  have ht0 : 0 ≤ t := by linarith only [ht, hm]
  have ht1 : t < 1 := by linarith only [ht, hm']
  have gap (i a : ℕ) : 0 ≤ ((i:ℝ)-a)*((i:ℝ)-a-1) := by
    rcases le_or_gt i a with h | h
    · have h' : (i:ℝ) ≤ a := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (by linarith only [h'])
    · have h' : (a:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      exact mul_nonneg (by linarith only [h']) (by linarith only [h'])
  have compareSum (p : ℕ → ℝ) (hp : laws p) (f g : ℕ → ℝ) (u w : ℝ)
      (hf : HasSum (fun i => p i*f i) u) (hg : HasSum (fun i => p i*g i) w)
      (h : ∀ i, f i ≤ g i) :
      u ≤ w ∧ (u = w ↔ ∀ i, 0 < p i → f i = g i) := by
    have hl : ∀ i, p i*f i ≤ p i*g i := fun i =>
      mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    refine ⟨hasSum_le hl hf hg, ?_, ?_⟩
    · intro he i hi
      by_contra hn
      exact (hasSum_lt (i := i) hl
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne (h i) hn) hi) hf hg).ne he
    · intro he
      apply hf.unique
      apply hg.congr_fun
      intro i
      rcases (hp.1 i).eq_or_lt with hz | hi
      · rw [← hz, zero_mul, zero_mul]
      · rw [he i hi]
  have moment (p : ℕ → ℝ) (hp : laws p) :
      HasSum (fun i : ℕ => p i*((i:ℝ)-μ)^2) (V p) ∧
      HasSum (fun i : ℕ => p i*(i:ℝ)^2) (V p + μ^2) := by
    let S := ∑' i : ℕ, p i*(i:ℝ)^2
    have hs : HasSum (fun i : ℕ => p i*(i:ℝ)^2) S := hp.2.2.2.hasSum
    have hv : HasSum (fun i : ℕ => p i*((i:ℝ)-μ)^2)
        (S - (2*μ)*μ + μ^2*1) := by
      apply ((hs.sub (hp.2.2.1.mul_left (2*μ))).add (hp.2.1.mul_left (μ^2))).congr_fun
      intro i
      ring
    have he : V p = S - (2*μ)*μ + μ^2*1 := hv.tsum_eq
    exact ⟨hv.summable.hasSum, by rw [show V p + μ^2 = S by linear_combination he]; exact hs⟩
  have poly (p : ℕ → ℝ) (hp : laws p) (f : ℝ → ℝ) (A B C : ℝ)
      (h : ∀ x, f x = A*x^2+B*x+C) :
      HasSum (fun i : ℕ => p i*f i) (A*(V p + μ^2)+B*μ+C) := by
    have hs := ((((moment p hp).2.mul_left A).add
      (hp.2.2.1.mul_left B)).add (hp.2.1.mul_left C))
    rw [mul_one] at hs
    apply hs.congr_fun
    intro i
    rw [h]
    ring
  have dev (p : ℕ → ℝ) (hp : laws p) :
      HasSum (fun i : ℕ => p i*H i) (D p) := by
    have ha : Summable (fun i : ℕ => p i*|(i:ℝ)-μ|) := by
      refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp.1 i) (abs_nonneg _))
        ?_ (hp.2.2.1.add (hp.2.1.mul_right μ)).summable
      intro i
      change p i*|(i:ℝ)-μ| ≤ p i*i+p i*μ
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
      have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
      exact abs_le.mpr ⟨by linarith only [hi], by linarith only [hμ]⟩
    have hs := ((ha.hasSum.add (hp.2.1.mul_right μ)).sub hp.2.2.1).mul_right ((2:ℝ)⁻¹)
    rw [one_mul, add_sub_cancel_right, ← div_eq_mul_inv] at hs
    apply hs.congr_fun
    intro i
    dsimp only [H]
    rcases le_total (i:ℝ) μ with hi | hi
    · rw [max_eq_left (sub_nonneg.mpr hi), abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hi), abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
  have vmin (p : ℕ → ℝ) (hp : laws p) : t*(1-t) ≤ V p := by
    have hs := poly p hp (fun x => (x-m)*(x-m-1)) 1 (-(2*(m:ℝ)+1))
      ((m:ℝ)*((m:ℝ)+1)) (by intro x; ring)
    have hn : 0 ≤ 1*(V p+μ^2) + (-(2*(m:ℝ)+1))*μ + (m:ℝ)*((m:ℝ)+1) :=
      hasSum_le (fun i => mul_nonneg (hp.1 i) (gap i m)) hasSum_zero hs
    rw [ht]
    linear_combination hn
  have dmin (p : ℕ → ℝ) (hp : laws p) :
      t*(1-t) ≤ D p ∧ (D p = t*(1-t) ↔
        ∀ i, 0 < p i → i=m ∨ i=⌈μ⌉₊) := by
    let k : ℝ := if t=0 then 1/2 else t
    have hk : 0 < k ∧ k < 1 ∧ k*t = t*t := by
      dsimp only [k]
      split
      · rename_i hz
        norm_num [hz]
      · rename_i hz
        exact ⟨lt_of_le_of_ne ht0 (Ne.symm hz), ht1, rfl⟩
    let F : ℝ → ℝ := fun x => t-k*(x-m)
    have hF : HasSum (fun i : ℕ => p i*F i) (t*(1-t)) := by
      have hs := poly p hp F 0 (-k) (t+k*m) (by intro x; dsimp only [F]; ring)
      have he : 0*(V p+μ^2) + -k*μ + (t+k*m) = t*(1-t) := by
        have he' : μ = t+m := by linarith only [ht]
        rw [he']
        linear_combination -hk.2.2
      rw [he] at hs
      exact hs
    have hpoint (i : ℕ) : F i ≤ H i ∧ (F i = H i ↔ i=m ∨ i=⌈μ⌉₊) := by
      rcases lt_trichotomy i m with hi | hi | hi
      · have hil : (i:ℝ) < m := by exact_mod_cast hi
        have hh : F i < H i := by
          refine lt_of_lt_of_le ?_ (le_max_left (μ-(i:ℝ)) 0)
          dsimp only [F]
          nlinarith only [ht, mul_pos (sub_pos.mpr hk.2.1) (sub_pos.mpr hil)]
        have hic : i < ⌈μ⌉₊ := hi.trans_le (Nat.floor_le_ceil μ)
        exact ⟨hh.le, iff_of_false hh.ne (not_or.mpr ⟨hi.ne, hic.ne⟩)⟩
      · subst i
        have he : F m = H m := by
          dsimp only [F,H]
          rw [max_eq_left (sub_nonneg.mpr hm), sub_self, mul_zero, sub_zero, ht]
        exact ⟨he.le, iff_of_true he (Or.inl rfl)⟩
      · have hil : (m:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
        have hh : H i = 0 := max_eq_right (sub_nonpos.mpr (hm'.le.trans hil))
        rw [hh]
        by_cases hz : t=0
        · have hc : ⌈μ⌉₊ ≤ m := Nat.ceil_le.mpr (by linarith only [ht,hz])
          have hf : F i < 0 := by
            dsimp only [F]
            rw [hz]
            exact sub_neg.mpr (mul_pos hk.1 (by linarith only [hil]))
          exact ⟨hf.le, iff_of_false hf.ne
            (not_or.mpr ⟨hi.ne', (hc.trans_lt hi).ne'⟩)⟩
        · have hc : ⌈μ⌉₊ = m+1 := by
            apply le_antisymm
            · exact Nat.ceil_le.mpr (by rw [Nat.cast_add,Nat.cast_one]; exact hm'.le)
            · exact Nat.add_one_le_ceil_iff.mpr
                (by linarith only [ht, lt_of_le_of_ne ht0 (Ne.symm hz)])
          have hk' : k=t := ite_eq_right hz
          have he : F i = -k*((i:ℝ)-((m:ℝ)+1)) := by
            dsimp only [F]
            rw [hk']
            ring
          rw [he, hc]
          refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.1.le)
            (sub_nonneg.mpr hil), ?_, ?_⟩
          · intro heq
            have hi' := sub_eq_zero.mp
              ((mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hk.1.ne'))
            right
            exact_mod_cast hi'
          · rintro (h | h)
            · exact (hi.ne' h).elim
            · rw [h, Nat.cast_add, Nat.cast_one, sub_self, mul_zero]
    have hc := compareSum p hp (fun i => F i) (fun i => H i) _ _ hF (dev p hp)
      (fun i => (hpoint i).1)
    exact ⟨hc.1, fun he i hi => (hpoint i).2.mp (hc.2.mp he.symm i hi),
      fun he => (hc.2.mpr (fun i hi => (hpoint i).2.mpr (he i hi))).symm⟩
  have two (z : ℕ × ℕ) (hl : (z.1:ℝ) ≤ μ) (hr : μ < (z.2:ℝ)) :
      ∃ p, laws p ∧ V p = W z ∧ D p = E z ∧
        ∀ i, 0 < p i → i=z.1 ∨ i=z.2 := by
    let L := μ-(z.1:ℝ)
    let R := (z.2:ℝ)-μ
    let d := (z.2:ℝ)-z.1
    have hd : 0 < d := sub_pos.mpr (hl.trans_lt hr)
    have hL : 0 ≤ L := sub_nonneg.mpr hl
    have hR : 0 < R := sub_pos.mpr hr
    let p : ℕ → ℝ := fun i =>
      (if i=z.1 then R/d else 0) + (if i=z.2 then L/d else 0)
    have hs (f : ℕ → ℝ) : HasSum (fun i => p i*f i) (R/d*f z.1 + L/d*f z.2) := by
      apply ((hasSum_ite_eq z.1 (R/d*f z.1)).add
        (hasSum_ite_eq z.2 (L/d*f z.2))).congr_fun
      intro i
      dsimp only [p]
      rw [add_mul]
      apply congrArg₂ (fun x y : ℝ => x+y)
      · by_cases h : i=z.1 <;> simp [h]
      · by_cases h : i=z.2 <;> simp [h]
    have hde : d ≠ 0 := hd.ne'
    have hdr : d = R+L := by dsimp only [d,R,L]; ring
    have hmass : HasSum p 1 := by
      have h := (hasSum_ite_eq z.1 (R/d)).add (hasSum_ite_eq z.2 (L/d))
      rw [← add_div, ← hdr, div_self hde] at h
      exact h
    have hmean : HasSum (fun i : ℕ => p i*i) μ := by
      have h := hs (fun i => (i:ℝ))
      have e : R/d*z.1+L/d*z.2=μ := by
        field_simp [hde]
        dsimp only [R,L,d]
        ring
      rw [e] at h
      exact h
    have hp : laws p := by
      refine ⟨?_, hmass, hmean, (hs (fun i => (i:ℝ)^2)).summable⟩
      intro i
      exact add_nonneg (ite_nonneg (div_nonneg hR.le hd.le) le_rfl)
        (ite_nonneg (div_nonneg hL hd.le) le_rfl)
    refine ⟨p,hp,?_,?_,?_⟩
    · rw [(moment p hp).1.unique (hs (fun i => ((i:ℝ)-μ)^2))]
      change R/d*((z.1:ℝ)-μ)^2 + L/d*((z.2:ℝ)-μ)^2 = L*R
      field_simp [hde]
      dsimp only [R,L,d]
      ring
    · rw [(dev p hp).unique (hs (fun i => H i))]
      change R/d*max (μ-(z.1:ℝ)) 0 + L/d*max (μ-(z.2:ℝ)) 0 = L*R/d
      rw [max_eq_left (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hr.le)]
      dsimp only [L]
      ring
    · intro i hi
      by_cases h : i=z.1
      · exact Or.inl h
      by_cases h' : i=z.2
      · exact Or.inr h'
      simp [p,h,h'] at hi
  have mix (p q : ℕ → ℝ) (hp : laws p) (hq : laws q) (u : ℝ)
      (hu : 0 ≤ u) (hu' : u ≤ 1) :
      ∃ r, laws r ∧ V r = (1-u)*V p + u*V q ∧ D r = (1-u)*D p + u*D q ∧
        ∀ i, 0 < r i → 0 < p i ∨ 0 < q i := by
    let r := fun i => (1-u)*p i + u*q i
    have hs (f : ℕ → ℝ) {a b : ℝ} (ha : HasSum (fun i => p i*f i) a)
        (hb : HasSum (fun i => q i*f i) b) :
        HasSum (fun i => r i*f i) ((1-u)*a+u*b) := by
      apply ((ha.mul_left (1-u)).add (hb.mul_left u)).congr_fun
      intro i
      dsimp only [r]
      ring
    have hr : laws r := by
      refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (hp.1 i))
        (mul_nonneg hu (hq.1 i)), ?_, ?_, ?_⟩
      · have hh := (hp.2.1.mul_left (1-u)).add (hq.2.1.mul_left u)
        rw [show (1-u)*1+u*1=1 by ring] at hh
        exact hh
      · have hh := hs (fun i => (i:ℝ)) hp.2.2.1 hq.2.2.1
        rw [show (1-u)*μ+u*μ=μ by ring] at hh
        exact hh
      · exact (hs (fun i => (i:ℝ)^2) (moment p hp).2 (moment q hq).2).summable
    refine ⟨r,hr,(moment r hr).1.unique
      (hs (fun i => ((i:ℝ)-μ)^2) (moment p hp).1 (moment q hq).1),
      (dev r hr).unique (hs (fun i => H i) (dev p hp) (dev q hq)), ?_⟩
    intro i hi
    by_contra! h
    have h1 := le_antisymm h.1 (hp.1 i)
    have h2 := le_antisymm h.2 (hq.1 i)
    simp [r,h1,h2] at hi
  let cover := fun Q : ℝ → ℝ =>
    (∀ i : ℕ, H i ≤ Q i) ∧
    ∃ A B C : ℝ, 0 < A ∧ ∀ x : ℝ, Q x = A*x^2+B*x+C
  let touch := fun (Q : ℝ → ℝ) (i : ℕ) => Q i = 0 ∨ Q i = μ-i
  have makeCover (Q : ℝ → ℝ) (u A c : ℝ) (ha : 0 < A)
      (h : ∀ x, Q x = c*(μ-x)+A*(x-u)*(x-u-1))
      (hh : ∀ i : ℕ, H i ≤ Q i) : cover Q := by
    refine ⟨hh,A,-c-A*(2*u+1),c*μ+A*u*(u+1),ha,?_⟩
    intro x
    rw [h]
    ring
  let leftQ := fun (a b : ℕ) (x : ℝ) =>
    μ-x+((b:ℝ)-μ)*(x-a)*(x-a-1)/(((b:ℝ)-a)*((b:ℝ)-a-1))
  let rightQ := fun (a b : ℕ) (x : ℝ) =>
    (μ-a)*(x-b)*(x-b-1)/(((b:ℝ)-a)*((b:ℝ)-a+1))
  have leftCover (a b : ℕ) (hb : μ < (b:ℝ)) (hw : (a:ℝ)+1 < b)
      (hs : 0 ≤ (a:ℝ)+1+b-2*μ) (hs' : (a:ℝ)+1+b-2*μ ≤ 1) :
      cover (leftQ a b) ∧ touch (leftQ a b) a ∧ touch (leftQ a b) (a+1) ∧
      touch (leftQ a b) b := by
    let h := (b:ℝ)-a
    let s := (a:ℝ)+1+b-2*μ
    have h1 : 0 < h-1 := by dsimp only [h]; linarith only [hw]
    have h0 : 0 < h := by linarith only [h1]
    have hd := mul_pos h0 h1
    have hr := sub_pos.mpr hb
    have hq (x : ℝ) : leftQ a b x = μ-x+((b:ℝ)-μ)*(x-a)*(x-a-1)/(h*(h-1)) := rfl
    refine ⟨?_, Or.inr ?_, Or.inr ?_, Or.inl ?_⟩
    · refine makeCover (leftQ a b) a (((b:ℝ)-μ)/(h*(h-1))) 1
        (div_pos hr hd) (by intro x; rw [hq]; ring) ?_
      intro i
      apply max_le
      · rw [hq]
        apply le_add_of_nonneg_right
        rw [mul_assoc]
        exact div_nonneg (mul_nonneg hr.le (gap i a)) hd.le
      · rw [hq]
        let d := (i:ℝ)-b
        have hgap : 0 ≤ d*(d-1) := gap i b
        have hgap' : 0 ≤ d*(d+1) := by
          dsimp only [d]
          convert gap b i using 1
          ring
        refine nonneg_of_mul_nonneg_left ?_ hd
        rw [add_mul, div_mul_cancel₀ _ hd.ne']
        rcases le_total 0 d with hi | hi
        · have he : (μ-(i:ℝ))*(h*(h-1)) + ((b:ℝ)-μ)*((i:ℝ)-a)*((i:ℝ)-a-1) =
              ((b:ℝ)-μ)*(d*(d-1))+h*s*d := by
            dsimp only [d,h,s]
            ring
          rw [he]
          exact add_nonneg (mul_nonneg hr.le hgap) (mul_nonneg (mul_nonneg h0.le hs) hi)
        · have he : (μ-(i:ℝ))*(h*(h-1)) + ((b:ℝ)-μ)*((i:ℝ)-a)*((i:ℝ)-a-1) =
              ((b:ℝ)-μ)*(d*(d+1))+(h-1)*(s-1)*d := by
            dsimp only [d,h,s]
            ring
          rw [he]
          exact add_nonneg (mul_nonneg hr.le hgap') (mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.mpr hs')) hi)
    · rw [hq]
      ring
    · rw [hq, Nat.cast_add, Nat.cast_one]
      ring
    · rw [hq]
      change μ-(b:ℝ)+((b:ℝ)-μ)*h*(h-1)/(h*(h-1))=0
      rw [mul_assoc, mul_div_cancel_right₀ _ hd.ne']
      ring
  have rightCover (a b : ℕ) (ha : (a:ℝ) < μ) (hb : μ < (b:ℝ))
      (hs : -1 ≤ (a:ℝ)+b-2*μ) (hs' : 0 < a → (a:ℝ)+b-2*μ ≤ 0) :
      cover (rightQ a b) ∧ touch (rightQ a b) a ∧ touch (rightQ a b) b ∧
      touch (rightQ a b) (b+1) := by
    let h := (b:ℝ)-a
    let s := (a:ℝ)+b-2*μ
    have h0 : 0 < h := sub_pos.mpr (ha.trans hb)
    have h1 : 0 < h+1 := by linarith only [h0]
    have hd := mul_pos h0 h1
    have hl := sub_pos.mpr ha
    have hq (x : ℝ) : rightQ a b x = (μ-a)*(x-b)*(x-b-1)/(h*(h+1)) := rfl
    refine ⟨?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩
    · refine makeCover (rightQ a b) b ((μ-a)/(h*(h+1))) 0
        (div_pos hl hd) (by intro x; rw [hq]; ring) ?_
      intro i
      apply max_le
      · rw [hq, le_div_iff₀ hd, ← sub_nonneg]
        let d := (i:ℝ)-a
        have hgap : 0 ≤ d*(d-1) := gap i a
        have hgap' : 0 ≤ d*(d+1) := by
          dsimp only [d]
          convert gap a i using 1
          ring
        rcases le_or_gt 0 d with hi | hi
        · have he : (μ-a)*((i:ℝ)-b)*((i:ℝ)-b-1) - (μ-(i:ℝ))*(h*(h+1)) =
              (μ-a)*(d*(d-1))+h*(s+1)*d := by
            dsimp only [d,h,s]
            ring
          rw [he]
          have hp : 0 ≤ s+1 := by dsimp only [s]; linarith only [hs]
          exact add_nonneg (mul_nonneg hl.le hgap) (mul_nonneg (mul_nonneg h0.le hp) hi)
        · have he : (μ-a)*((i:ℝ)-b)*((i:ℝ)-b-1) - (μ-(i:ℝ))*(h*(h+1)) =
              (μ-a)*(d*(d+1))+(h+1)*s*d := by
            dsimp only [d,h,s]
            ring
          rw [he]
          have hi' : (i:ℝ) < a := sub_neg.mp hi
          have ha' : (0:ℝ) < a := lt_of_le_of_lt (Nat.cast_nonneg i) hi'
          have hn : s ≤ 0 := hs' (by exact_mod_cast ha')
          exact add_nonneg (mul_nonneg hl.le hgap')
            (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1.le hn) hi.le)
      · rw [hq, mul_assoc]
        exact div_nonneg (mul_nonneg hl.le (gap i b)) hd.le
    · rw [hq, div_eq_iff hd.ne']
      dsimp only [h]
      ring
    · rw [hq]
      ring
    · rw [hq, Nat.cast_add, Nat.cast_one]
      ring
  have segment (z y : ℕ × ℕ) (v : ℝ) (Q : ℝ → ℝ)
      (hzl : (z.1:ℝ) ≤ μ) (hzr : μ < (z.2:ℝ))
      (hyl : (y.1:ℝ) ≤ μ) (hyr : μ < (y.2:ℝ))
      (hz : W z ≤ v) (hy : v ≤ W y) (hw : W z < W y)
      (hc : cover Q) (h1 : touch Q z.1) (h2 : touch Q z.2)
      (h3 : touch Q y.1) (h4 : touch Q y.2) :
      let M := E z+(v-W z)*(E y-E z)/(W y-W z)
      IsGreatest (Z v) M ∧
      (∀ p, laws p → V p ≤ v → (D p=M ↔ V p=v ∧ ∀ i, 0 < p i → touch Q i)) ∧
      ∃ p, laws p ∧ V p = v ∧ D p = M ∧
        ∀ i, 0 < p i → (i=z.1 ∨ i=z.2) ∨ (i=y.1 ∨ i=y.2) := by
    intro M
    obtain ⟨p,hp,hpv,hpd,hps⟩ := two z hzl hzr
    obtain ⟨q,hq,hqv,hqd,hqs⟩ := two y hyl hyr
    let u := (v-W z)/(W y-W z)
    have hd := sub_pos.mpr hw
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hz) hd.le
    have hu' : u ≤ 1 := (div_le_one hd).mpr (by linarith only [hy])
    obtain ⟨r,hr,hrv,hrd,hrs⟩ := mix p q hp hq u hu hu'
    rw [hpv,hqv] at hrv
    rw [hpd,hqd] at hrd
    have rv : V r = v := by
      have he : u*(W y-W z) = v-W z := div_mul_cancel₀ _ hd.ne'
      linear_combination hrv + he
    have rd : D r = M := by
      rw [hrd]
      dsimp only [u,M]
      ring
    have rs (i : ℕ) (hi : 0 < r i) : (i=z.1 ∨ i=z.2) ∨ (i=y.1 ∨ i=y.2) :=
      (hrs i hi).imp (hps i) (hqs i)
    have rt (i : ℕ) (hi : 0 < r i) : touch Q i := by
      rcases rs i hi with (e | e) | (e | e)
      · exact e.symm ▸ h1
      · exact e.symm ▸ h2
      · exact e.symm ▸ h3
      · exact e.symm ▸ h4
    obtain ⟨hh,A,B,C,hA,hQ⟩ := hc
    have heq (i : ℕ) : H i = Q i ↔ touch Q i := by
      constructor
      · intro he
        change Q i = 0 ∨ Q i = μ-i
        rw [← he]
        rcases le_total (μ-(i:ℝ)) 0 with h | h
        · exact Or.inl (max_eq_right h)
        · exact Or.inr (max_eq_left h)
      · intro he
        apply le_antisymm (hh i)
        rcases he with he | he
        · rw [he]
          exact le_max_right _ _
        · rw [he]
          exact le_max_left _ _
    let F := fun w : ℝ => A*(w+μ^2)+B*μ+C
    have cmp (s : ℕ → ℝ) (hs : laws s) :
        D s ≤ F (V s) ∧ (D s = F (V s) ↔ ∀ i, 0 < s i → touch Q i) := by
      have h := compareSum s hs (fun i => H i) (fun i => Q i) _ _
        (dev s hs) (poly s hs Q A B C hQ) hh
      exact ⟨h.1,fun e i hi => (heq i).mp (h.2.mp e i hi),
        fun e => h.2.mpr (fun i hi => (heq i).mpr (e i hi))⟩
    have fm : F v = M := by
      rw [← rv, ← (cmp r hr).2.mpr rt, rd]
    have monoF : StrictMono F := by
      intro x y hxy
      dsimp only [F]
      linear_combination mul_pos hA (sub_pos.mpr hxy)
    refine ⟨⟨⟨r,hr,rv.le,rd⟩,?_⟩,?_,r,hr,rv,rd,rs⟩
    · rintro x ⟨s,hs,hv,rfl⟩
      exact (cmp s hs).1.trans ((monoF.monotone hv).trans_eq fm)
    · intro s hs hv
      rw [← fm]
      constructor
      · intro he
        have e := le_antisymm (monoF.monotone hv) (he.ge.trans (cmp s hs).1)
        exact ⟨monoF.injective e,(cmp s hs).2.mp (he.trans e.symm)⟩
      · rintro ⟨e,et⟩
        exact ((cmp s hs).2.mpr et).trans (congrArg F e)
  let δ := min μ (1/2 : ℝ)
  have hδ : 0 < δ := lt_min hμ (by norm_num)
  have hδ1 : δ ≤ μ := min_le_left _ _
  have hδ2 : δ ≤ 1/2 := min_le_right _ _
  let good := fun z : ℕ × ℕ =>
    (z.1:ℝ) ≤ μ ∧ μ < (z.2:ℝ) ∧ -1 ≤ (z.1:ℝ)+z.2-2*μ ∧
    (0 < z.1 → (z.1:ℝ)+z.2-2*μ ≤ 1)
  let price := fun (z y : ℕ × ℕ) (x : ℝ) =>
    if y.1 < z.1 then leftQ y.1 z.2 x else rightQ y.1 z.2 x
  have advance (z : ℕ × ℕ) (hg : good z) :
      good (step z) ∧ W z + δ ≤ W (step z) ∧
      cover (price z (step z)) ∧ touch (price z (step z)) z.1 ∧
      touch (price z (step z)) z.2 ∧ touch (price z (step z)) (step z).1 ∧
      touch (price z (step z)) (step z).2 := by
    rcases z with ⟨l,r⟩
    rcases hg with ⟨hl,hr,hs,hs'⟩
    change (l:ℝ) ≤ μ at hl
    change μ < (r:ℝ) at hr
    change -1 ≤ (l:ℝ)+r-2*μ at hs
    change 0 < l → (l:ℝ)+r-2*μ ≤ 1 at hs'
    have hlr : l < r := by exact_mod_cast hl.trans_lt hr
    have hw : (l:ℝ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hlr
    by_cases h : 0 < l ∧ 2*μ ≤ (l:ℝ)+r
    · have st : step (l,r) = (l-1,r) := ite_eq_left h
      have hl' : l-1 < l := Nat.sub_lt h.1 (by decide)
      have he : l-1+1=l := Nat.sub_add_cancel h.1
      have hc : ((l-1:ℕ):ℝ)+1 = l := by exact_mod_cast he
      have hu := hs' h.1
      have hd : δ ≤ (r:ℝ)-μ := by linarith only [h.2,hw,hδ2]
      obtain ⟨hq,ha,ha',hb⟩ := leftCover (l-1) r hr
        (by linarith only [hc,hl,hr]) (by linarith only [hc,h.2])
        (by linarith only [hc,hu])
      rw [he] at ha'
      have pq : price (l,r) (l-1,r) = leftQ (l-1) r := by
        funext x
        exact ite_eq_left hl'
      rw [st,pq]
      refine ⟨?_,?_,hq,ha',hb,ha,hb⟩
      · dsimp only [good]
        exact ⟨by linarith only [hc,hl],hr,by linarith only [hc,h.2],
          fun _ => by linarith only [hc,hu]⟩
      · dsimp only [W]
        rw [show ((l-1:ℕ):ℝ) = (l:ℝ)-1 by linarith only [hc]]
        linear_combination hd
    · have st : step (l,r) = (l,r+1) := ite_eq_right h
      have hn (hp : 0 < l) : (l:ℝ)+r-2*μ ≤ 0 := by
        have he : (l:ℝ)+r < 2*μ := lt_of_not_ge (fun hu => h ⟨hp,hu⟩)
        linarith only [he]
      have hd : δ ≤ μ-(l:ℝ) := by
        rcases Nat.eq_zero_or_pos l with he | hp
        · rw [he,Nat.cast_zero,sub_zero]
          exact hδ1
        · linarith only [hn hp,hw,hδ2]
      have hl' : (l:ℝ) < μ := by linarith only [hδ,hd]
      obtain ⟨hq,ha,hb,hb'⟩ := rightCover l r hl' hr hs hn
      have pq : price (l,r) (l,r+1) = rightQ l r := by
        funext x
        exact ite_eq_right (lt_irrefl l)
      rw [st,pq]
      refine ⟨?_,?_,hq,ha,hb,ha,hb'⟩
      · dsimp only [good]
        rw [Nat.cast_add,Nat.cast_one]
        exact ⟨hl,by linarith only [hr],by linarith only [hs],
          fun hp => by linarith only [hn hp]⟩
      · dsimp only [W]
        rw [Nat.cast_add,Nat.cast_one]
        linear_combination hd
  let seq := fun n : ℕ => (step^[n]) (m,m+1)
  have seq0 : seq 0 = (m,m+1) := rfl
  have seqS (n : ℕ) : seq (n+1) = step (seq n) :=
    Function.iterate_succ_apply' step n (m,m+1)
  have w0 : W (seq 0) = t*(1-t) := by
    rw [seq0]
    dsimp only [W]
    rw [Nat.cast_add,Nat.cast_one,ht]
    ring
  have e0 : E (seq 0) = t*(1-t) := by
    change W (seq 0) / (((m+1:ℕ):ℝ)-m) = t*(1-t)
    rw [w0,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,div_one]
  have inv (n : ℕ) : good (seq n) ∧ (n:ℝ)*δ ≤ W (seq n) := by
    induction n with
    | zero =>
      refine ⟨?_,?_⟩
      · rw [seq0]
        dsimp only [good]
        rw [Nat.cast_add,Nat.cast_one]
        exact ⟨hm,hm',by linarith only [hm'],fun _ => by linarith only [hm]⟩
      · rw [Nat.cast_zero,zero_mul,w0]
        exact mul_nonneg ht0 (sub_nonneg.mpr ht1.le)
    | succ n ih =>
      have h := advance (seq n) ih.1
      rw [seqS,Nat.cast_succ]
      exact ⟨h.1,by linear_combination h.2.1 + ih.2⟩
  constructor
  · intro v
    obtain ⟨p,hp,hv,hd,_⟩ := two (seq 0) (inv 0).1.1 (inv 0).1.2.1
    rw [w0] at hv
    rw [e0] at hd
    have hmem (h : t*(1-t) ≤ v) : t*(1-t) ∈ Z v := ⟨p,hp,hv.le.trans h,hd⟩
    refine ⟨⟨?_,fun h => ⟨_,hmem h⟩⟩,?_⟩
    · rintro ⟨x,q,hq,hqv,_⟩
      exact (vmin q hq).trans hqv
    intro h
    refine ⟨⟨hmem h,?_⟩,fun q hq _ => (dmin q hq).2,?_⟩
    · rintro x ⟨q,hq,_,rfl⟩
      exact (dmin q hq).1
    have hex : ∃ n : ℕ, v < W (seq n) := by
      obtain ⟨n,hn⟩ := exists_nat_gt (v/δ)
      exact ⟨n,((div_lt_iff₀ hδ).mp hn).trans_le (inv n).2⟩
    have hx := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro he
      rw [he,w0] at hx
      exact (not_lt.mpr h) hx
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hz : W (seq n) ≤ v := le_of_not_gt
      (Nat.find_min hex (show n < Nat.find hex by rw [hn]; exact Nat.lt_succ_self n))
    rw [hn,seqS] at hx
    have hg := (inv n).1
    obtain ⟨hg',hw,hc,h1,h2,h3,h4⟩ := advance (seq n) hg
    have hw' : W (seq n) < W (step (seq n)) := by linarith only [hw,hδ]
    have res := segment (seq n) (step (seq n)) v (price (seq n) (step (seq n)))
      hg.1 hg.2.1 hg'.1 hg'.2.1 hz hx.le hw' hc h1 h2 h3 h4
    exact ⟨n,hz,hx.le,hw',res.1,res.2.1⟩
  · intro j U ok
    let k := ⌊1+4*μ⌋₊
    have hk : (k:ℝ) = j := rfl
    have hj₁ : j ≤ 1+4*μ := Nat.floor_le (by linarith only [hμ])
    have hj₂ : 1+4*μ < j+1 := Nat.lt_floor_add_one _
    have hj : μ < j := by linarith only [hμ,hj₂]
    have hj0 := hμ.trans hj
    have hjp : 0 < j+1 := by linarith only [hj0]
    let v := μ+3*μ^2
    have fact (p : ℕ → ℝ) (hp : laws p) :
        (∑' i : ℕ, p i*(i:ℝ)*((i:ℝ)-1)) = V p+μ^2-μ := by
      have hs : HasSum (fun i : ℕ => p i*(i:ℝ)*((i:ℝ)-1)) (V p+μ^2-μ) := by
        apply ((moment p hp).2.sub hp.2.2.1).congr_fun
        intro i
        ring
      exact hs.tsum_eq
    have okIff (p : ℕ → ℝ) : ok p ↔ laws p ∧ V p ≤ v := by
      change (laws p ∧ (∑' i : ℕ, p i*(i:ℝ)*((i:ℝ)-1)) ≤ 4*μ^2) ↔ _
      dsimp only [v]
      constructor
      · rintro ⟨hp,hf⟩
        rw [fact p hp] at hf
        exact ⟨hp,by linarith only [hf]⟩
      · rintro ⟨hp,hv⟩
        refine ⟨hp,?_⟩
        rw [fact p hp]
        linarith only [hv]
    let z : ℕ × ℕ := (0,k)
    let y : ℕ × ℕ := (0,k+1)
    have hz0 : (z.1:ℝ) < μ := by simpa only [z,Nat.cast_zero] using hμ
    have hz1 : μ < (z.2:ℝ) := hj
    have hy1 : μ < (y.2:ℝ) := by
      change μ < ((k+1:ℕ):ℝ)
      rw [Nat.cast_add,Nat.cast_one,hk]
      linarith only [hj]
    have wz : W z = μ*(j-μ) := by
      dsimp only [W,z]
      rw [Nat.cast_zero,sub_zero,hk]
    have wy : W y = μ*(j+1-μ) := by
      dsimp only [W,y]
      rw [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,hk]
    have ez : E z = μ*(j-μ)/j := by
      change W z / ((k:ℝ)-(0:ℕ)) = _
      rw [wz,Nat.cast_zero,sub_zero,hk]
    have ey : E y = μ*(j+1-μ)/(j+1) := by
      change W y / (((k+1:ℕ):ℝ)-(0:ℕ)) = _
      rw [wy,Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,hk]
    have hz : W z ≤ v := by
      rw [wz]
      dsimp only [v]
      linear_combination mul_le_mul_of_nonneg_left hj₁ hμ.le
    have hy : v ≤ W y := by
      rw [wy]
      dsimp only [v]
      linear_combination mul_le_mul_of_nonneg_left hj₂.le hμ.le
    have hw : W y-W z = μ := by rw [wy,wz]; ring
    have hw' : W z < W y := by linarith only [hw,hμ]
    have hs : -1 ≤ ((0:ℕ):ℝ)+k-2*μ := by
      rw [Nat.cast_zero,hk]
      linarith only [hμ,hj₂]
    obtain ⟨hc,ha,hb,hb'⟩ := rightCover 0 k hz0 hz1 hs
      (fun h => (Nat.lt_irrefl 0 h).elim)
    have res := segment z y v (rightQ 0 k) hz0.le hz1 hz0.le hy1 hz hy hw'
      hc ha hb ha hb'
    have hmval : E z+(v-W z)*(E y-E z)/(W y-W z) = μ*(1-U) := by
      rw [hw,ez,ey,wz]
      change μ*(j-μ)/j + (μ+3*μ^2-μ*(j-μ))*
        (μ*(j+1-μ)/(j+1)-μ*(j-μ)/j)/μ = μ*(1-(2*j*μ-4*μ^2)/(j*(j+1)))
      field_simp [hμ.ne',hj0.ne',hjp.ne']
      ring
    let I : ℕ → ℝ := fun i => if i=0 then μ else 0
    have atZero (p : ℕ → ℝ) (hp : laws p) :
        μ*p 0 ≤ D p ∧ (μ*p 0 = D p ↔ ∀ i, 0 < p i → I i = H i) := by
      have hi : HasSum (fun i => p i*I i) (μ*p 0) := by
        apply (hasSum_ite_eq (0:ℕ) (μ*p 0)).congr_fun
        intro i
        by_cases he : i=0
        · subst i
          simp [I,mul_comm]
        · simp [I,he]
      apply compareSum p hp I (fun i => H i) _ _ hi (dev p hp)
      intro i
      by_cases he : i=0
      · subst i
        simp [I,H,max_eq_left hμ.le]
      · rw [show I i = 0 from ite_eq_right he]
        exact le_max_right _ _
    constructor
    · obtain ⟨p,hp,hv,hd,hsupp⟩ := res.2.2
      rw [hmval] at hd
      refine ⟨p,(okIff p).mpr ⟨hp,hv.le⟩,?_,hd⟩
      apply mul_left_cancel₀ hμ.ne'
      rw [← hd]
      apply (atZero p hp).2.mpr
      intro i hi
      by_cases he : i=0
      · subst i
        simp [I,H,max_eq_left hμ.le]
      · have hil : μ ≤ (i:ℝ) := by
          rcases hsupp i hi with (e | e) | (e | e)
          · exact (he e).elim
          · rw [e]
            exact hz1.le
          · exact (he e).elim
          · rw [e]
            exact hy1.le
        rw [show I i = 0 from ite_eq_right he]
        exact (max_eq_right (sub_nonpos.mpr hil)).symm
    · intro p hp
      obtain ⟨hl,hv⟩ := (okIff p).mp hp
      have hd : D p ≤ μ*(1-U) := by
        rw [← hmval]
        exact res.1.2 (show D p ∈ Z v from ⟨p,hl,hv,rfl⟩)
      exact ⟨le_of_mul_le_mul_left ((atZero p hl).1.trans hd) hμ,hd⟩
