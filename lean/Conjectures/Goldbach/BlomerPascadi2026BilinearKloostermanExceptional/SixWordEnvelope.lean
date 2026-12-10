import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordProductRows

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem six_last_section {q H : ℕ} (hq : 0 < q) (γ : ZMod q) (u v : ShiftPair) (s : Finset ShiftPair)
    (hs : ∀ w ∈ s, w ∈ pairBox H ∧ sixConditions q γ (u,v,w)) :
    (s.card : ℝ) ≤ (1+2*(H:ℝ)*(q.gcd (1-v.1*v.2).natAbs)/q)^2 := by
  let z := 1-v.1*v.2
  let F := 1+2*(H:ℝ)*(q.gcd z.natAbs)/q
  have hleft : ((s.image Prod.fst).card : ℝ) ≤ F := by
    apply linear_congruence_size_real q H hq z
    · intro x hx; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_product.mp (hs w hw).1).1
    · intro x hx y hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hy
      exact (six_outer_linear γ (hs _ hw).2 (hs _ hw').2).1
  have hright : ((s.image Prod.snd).card : ℝ) ≤ F := by
    apply linear_congruence_size_real q H hq z
    · intro x hx; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_product.mp (hs w hw).1).2
    · intro x hx y hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hy
      exact (six_outer_linear γ (hs _ hw).2 (hs _ hw').2).2
  change (s.card : ℝ) ≤ F^2
  calc
    _ ≤ ((s.image Prod.fst).card : ℝ)*(s.image Prod.snd).card := by exact_mod_cast card_by_projections s
    _ ≤ _ := by rw [sq]; gcongr

theorem six_good_level {q d H B : ℕ} [NeZero q] (hdq : d ∣ q) (hH : H ≤ q) (γ : ZMod q) (hγ : γ^2=1)
    (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B) (s : Finset SixShifts)
    (hs : ∀ z ∈ s, z ∈ sixBox H ∧ sixConditions q γ z ∧ q.gcd (1-z.2.1.1*z.2.1.2).natAbs=d ∧
      z.1.1*z.1.2≠0 ∧ z.2.1.1*z.2.1.2≠0) :
    (s.card : ℝ) ≤ ((2*(B:ℝ))*(1+2*(H:ℝ)^2/d)) *
      (min ((2*(B:ℝ))*(1+2*(H:ℝ)^2/q)) (1+(2+6*(q.divisors.card:ℝ))*(H:ℝ)/d) *
        (1+2*(H:ℝ)*d/q)^2) := by
  let U := s.image Prod.fst
  let V (u : ShiftPair) := (rightSection s u).image Prod.fst
  let W (u v : ShiftPair) := rightSection (rightSection s u) v
  let X := 2*(B:ℝ)*(1+2*(H:ℝ)^2/d)
  let Y := min ((2*(B:ℝ))*(1+2*(H:ℝ)^2/q)) (1+(2+6*(q.divisors.card:ℝ))*(H:ℝ)/d)
  let Z := (1+2*(H:ℝ)*d/q)^2
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hU {u : ShiftPair} (hu : u ∈ U) : ∃ v w, (u,v,w) ∈ s := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu; exact ⟨z.2.1,z.2.2,hz⟩
  have hV {u v : ShiftPair} (hv : v ∈ V u) : ∃ w, (u,v,w) ∈ s := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv; exact ⟨z.2,mem_right_section.mp hz⟩
  have hW {u v w : ShiftPair} (hw : w ∈ W u v) : (u,v,w) ∈ s := mem_right_section.mp (mem_right_section.mp hw)
  have hUcard : (U.card:ℝ) ≤ X := by
    apply nonzero_product_pairs_real d H B U hB
    · intro u hu; obtain ⟨v,w,h⟩ := hU hu
      obtain ⟨hb,_,_,hn,_⟩ := hs _ h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp (six_box_pair hb).1
      exact ⟨hx,hy,hn⟩
    · intro u hu u' hu'
      obtain ⟨v,w,h⟩ := hU hu; obtain ⟨v',w',h'⟩ := hU hu'
      obtain ⟨_,hr,he,_⟩ := hs _ h; obtain ⟨_,hr',he',_⟩ := hs _ h'
      exact (six_level_reductions hdq γ hγ _ hr he).1.trans (six_level_reductions hdq γ hγ _ hr' he').1.symm
  have hVcard (u : ShiftPair) : ((V u).card : ℝ) ≤ Y := by
    have hvbox (v : ShiftPair) (hv : v ∈ V u) : v.1 ∈ symmetricInterval H ∧ v.2 ∈ symmetricInterval H ∧ v.1*v.2≠0 := by
      obtain ⟨w,h⟩ := hV hv
      obtain ⟨hb,_,_,_,hn⟩ := hs _ h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp (six_box_pair hb).2.1
      exact ⟨hx,hy,hn⟩
    have hvprod (v : ShiftPair) (hv : v ∈ V u) (v' : ShiftPair) (hv' : v' ∈ V u) : v.1*v.2 ≡ v'.1*v'.2 [ZMOD q] := by
      obtain ⟨w,h⟩ := hV hv; obtain ⟨w',h'⟩ := hV hv'
      exact six_middle_product γ (hs _ h).2.1 (hs _ h').2.1
    have huv (v : ShiftPair) (hv : v ∈ V u) :
        d.Coprime v.1.natAbs ∧ (v.1 : ZMod d) = ZMod.castHom hdq (ZMod d) γ * (u.2 : ZMod d) := by
      obtain ⟨w,h⟩ := hV hv
      obtain ⟨_,hr,he,_⟩ := hs _ h
      exact (six_level_reductions hdq γ hγ _ hr he).2
    apply le_min (nonzero_product_pairs_real q H B _ hB hvbox hvprod)
    apply restricted_product_rows q d H hq hdq hH _ (fun v hv => ⟨(hvbox v hv).1,(hvbox v hv).2.1⟩)
      (fun v hv => (huv v hv).1) _ hvprod
    intro v hv v' hv'
    exact (ZMod.intCast_eq_intCast_iff ..).mp ((huv _ hv).2.trans (huv _ hv').2.symm)
  have hWcard (u v : ShiftPair) (hv : v ∈ V u) : ((W u v).card : ℝ) ≤ Z := by
    obtain ⟨w,hw⟩ := hV hv
    have hd := (hs _ hw).2.2.1
    have hh := six_last_section hq γ u v (W u v) (fun w hw => ⟨(six_box_pair (hs _ (hW hw)).1).2.2,(hs _ (hW hw)).2.1⟩)
    simpa only [Z,← hd] using hh
  have hY : 0 ≤ Y := le_min (by positivity) (by positivity)
  have hZ : 0 ≤ Z := sq_nonneg _
  apply card_by_right_sections s X (Y*Z) hUcard (mul_nonneg hY hZ)
  intro u _
  exact card_by_right_sections _ Y Z (hVcard u) hZ (hWcard u)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem zero_product_card (H : ℕ) (s : Finset ShiftPair)
    (hs : ∀ u ∈ s, u ∈ pairBox H ∧ u.1*u.2=0) : s.card ≤ 2*(symmetricInterval H).card := by
  let I := symmetricInterval H
  let f (u : ShiftPair) : Bool × ℤ := if u.1=0 then (true,u.2) else (false,u.1)
  calc
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ I).card := by
      apply Finset.card_le_card_of_injOn f
      · intro u hu
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hs _ hu).1
        by_cases hz : u.1=0 <;> simp [f,hz,I,hx,hy]
      · intro u hu v hv he
        have hzu := mul_eq_zero.mp (hs _ hu).2
        have hzv := mul_eq_zero.mp (hs _ hv).2
        by_cases h : u.1=0 <;> by_cases h' : v.1=0 <;> simp [f,h,h'] at he
        · exact Prod.ext (h.trans h'.symm) he
        · exact Prod.ext he ((hzu.resolve_left h).trans (hzv.resolve_left h').symm)
    _ = _ := by simp [I]

theorem zero_product_real {H : ℕ} (hH : 0 < H) (s : Finset ShiftPair)
    (hs : ∀ u ∈ s, u ∈ pairBox H ∧ u.1*u.2=0) : (s.card : ℝ) ≤ 6*H := by
  apply Nat.cast_le.mpr (zero_product_card H s hs) |>.trans
  rw [centered_interval_card]
  push_cast
  have h : (1:ℝ) ≤ H := by exact_mod_cast hH
  linarith

theorem any_product_real {q H B : ℕ} (hH : 0 < H) (hHq : H ≤ q) (hB1 : 0 < B)
    (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B) (s : Finset ShiftPair)
    (hs : ∀ u ∈ s, u ∈ pairBox H) (hc : ∀ u ∈ s, ∀ v ∈ s, u.1*u.2 ≡ v.1*v.2 [ZMOD q]) :
    (s.card : ℝ) ≤ 12*B*H := by
  let F (u : ShiftPair) := u.1*u.2 = 0
  let Z := s.filter F
  let G := s.filter fun u => ¬ F u
  have hz : (Z.card : ℝ) ≤ 6*H := zero_product_real hH Z (fun u hu => ⟨hs _ (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩)
  have hg := nonzero_product_pairs_real q H B G hB (fun u hu => by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hs _ (Finset.mem_filter.mp hu).1)
    exact ⟨h1,h2,(Finset.mem_filter.mp hu).2⟩)
    (fun u hu v hv => hc _ (Finset.mem_filter.mp hu).1 _ (Finset.mem_filter.mp hv).1)
  have hQ : (0:ℝ)<q := by exact_mod_cast hH.trans_le hHq
  have h1 : (1:ℝ)≤H := by exact_mod_cast hH
  have h2 : (1:ℝ)≤B := by exact_mod_cast hB1
  have hh : 2*(H:ℝ)^2/q ≤ 2*H := (div_le_iff₀ hQ).mpr (by
    have : (H:ℝ)≤q := by exact_mod_cast hHq
    nlinarith [mul_le_mul_of_nonneg_left this (show 0≤(H:ℝ) by positivity)])
  have he : Z.card+G.card=s.card := Finset.card_filter_add_card_filter_not ..
  rw [← he,Nat.cast_add]
  calc
    _ ≤ 6*(H:ℝ)+(2*(B:ℝ))*(1+2*(H:ℝ)^2/q) := add_le_add hz hg
    _ ≤ 6*(H:ℝ)+(2*(B:ℝ))*(3*H) := by gcongr; linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h2 (show 0≤(H:ℝ) by positivity)]

theorem coprime_abs_of_unit {q : ℕ} {x : ℤ} (hu : IsUnit (x : ZMod q)) : q.gcd x.natAbs=1 := by
  have hnu : IsUnit (x.natAbs : ZMod q) := by
    obtain he | he := Int.natAbs_eq x
    · have hh := congrArg (fun z : ℤ => (z : ZMod q)) he
      rw [Int.cast_natCast] at hh
      exact (congrArg IsUnit hh).mp hu
    · have hneg : (-(x : ZMod q)) = (x.natAbs : ZMod q) := by
        have h := congrArg (fun z : ℤ => (z : ZMod q)) he
        simp only [Int.cast_neg,Int.cast_natCast] at h
        rw [h,neg_neg]
      exact hneg ▸ hu.neg
  exact ((ZMod.isUnit_iff_coprime ..).mp hnu).symm

theorem six_zero_last {q H : ℕ} (hq : 0 < q) (hHq : H ≤ q) (γ : ZMod q) (hγ : γ^2=1)
    (u v : ShiftPair) (s : Finset ShiftPair) (hs : ∀ w ∈ s, w ∈ pairBox H ∧ sixConditions q γ (u,v,w))
    (hz : u.1*u.2=0 ∨ v.1*v.2=0) : (s.card : ℝ) ≤ 9 := by
  obtain h | h := s.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨w,hw⟩ := h
  have hγu : IsUnit γ := isUnit_of_mul_isUnit_left (by rw [← sq,hγ]; exact isUnit_one : IsUnit (γ*γ))
  have hg : q.gcd (1-v.1*v.2).natAbs=1 := by
    apply coprime_abs_of_unit
    rcases hz with h | h
    · have he := (hs _ hw).2.1
      change 1-(v.1:ZMod q)*(v.2:ZMod q) = γ*((u.1:ZMod q)*(u.2:ZMod q)-1) at he
      have h0 : (u.1:ZMod q)*(u.2:ZMod q)=0 := by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod q)) h
      rw [h0,zero_sub,mul_neg,mul_one] at he
      simpa only [Int.cast_sub,Int.cast_one,Int.cast_mul,he] using hγu.neg
    · simp [h]
  have hh := six_last_section hq γ u v s hs
  rw [hg,Nat.cast_one,mul_one] at hh
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hHR : (H:ℝ)≤q := by exact_mod_cast hHq
  have hle : 2*(H:ℝ)/q ≤ 2 := (div_le_iff₀ hqR).mpr (by linarith)
  exact hh.trans ((pow_le_pow_left₀ (by positivity) (show 1+2*(H:ℝ)/q≤3 by linarith) 2).trans_eq (by norm_num))

end BlomerPascadiResearch

end

section

namespace BlomerPascadiResearch

/-- Optimize the middle product count in the two ranges of its gcd with q. -/
theorem six_level_envelope {q h d B T : ℝ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hhq : h ≤ q)
    (hd : 1 ≤ d) (hdq : d ≤ q) (hB : 1 ≤ B) (hT : 1 ≤ T) :
    (2*B*(1+2*h^2/d))*(min (2*B*(1+2*h^2/q)) (1+(2+6*T)*h/d)*(1+2*h*d/q)^2) ≤
      600*B^2*T*h^2*(1+h^2/q) := by
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < d := by linarith
  have hh0 : 0 < h := by linarith
  have hB0 : 0 < B := by linarith
  have hT0 : 0 < T := by linarith
  let U := 1+h^2/q
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let m := min (2*B*(1+2*h^2/q)) (1+(2+6*T)*h/d)
  have hm : 0 ≤ m := le_min (by positivity) (by positivity)
  change _*(m*_) ≤ 600*B^2*T*h^2*U
  by_cases hsmall : h*d ≤ q
  · have hF : 1+2*h*d/q ≤ 3 := by
      have h : 2*h*d/q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith
    have hX : 2*B*(1+2*h^2/d) ≤ 6*B*h^2 := by
      have h1 : 2*h^2/d ≤ 2*h^2 := (div_le_self (by positivity) hd)
      have h2 : 1 ≤ h^2 := one_le_pow₀ hh
      nlinarith [mul_le_mul_of_nonneg_left h1 hB0.le, mul_le_mul_of_nonneg_left h2 hB0.le]
    have hY : m ≤ 4*B*U := (min_le_left _ _).trans (by
      dsimp only [U]; rw [mul_div_assoc]; nlinarith)
    calc
      _ ≤ (6*B*h^2)*((4*B*U)*3^2) := by gcongr
      _ = 216*B^2*h^2*U := by ring
      _ ≤ _ := by
        calc
          _ ≤ 216*B^2*T*h^2*U := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hT) (sq_nonneg _)) hU
          _ ≤ _ := by gcongr <;> norm_num
  · have hF : 1+2*h*d/q ≤ 3*h*d/q := by
      apply (le_div_iff₀ hq0).mpr
      field_simp
      nlinarith
    have hX : 2*B*(1+2*h^2/d) ≤ 4*B*(1+h^2/d) := by rw [mul_div_assoc]; nlinarith
    have hY : m ≤ 8*T*(1+h/d) := (min_le_right _ _).trans (by
      have hh' : 0 ≤ h/d := by positivity
      have hT' := mul_le_mul_of_nonneg_right hT hh'
      rw [mul_div_assoc,mul_add,add_mul,mul_one]
      nlinarith)
    calc
      _ ≤ (4*B*(1+h^2/d))*((8*T*(1+h/d))*(3*h*d/q)^2) := by gcongr
      _ = 288*B*T*h^2*(d+h^2)*(d+h)/q^2 := by field_simp; ring
      _ ≤ 288*B*T*h^2*(q+h^2)*(q+q)/q^2 := by gcongr
      _ = 576*B*T*h^2*U := by dsimp only [U]; field_simp; ring
      _ ≤ 600*B^2*T*h^2*U := by
        have hb : 576*B ≤ 600*B^2 := by nlinarith [mul_le_mul_of_nonneg_left hB hB0.le]
        gcongr

end BlomerPascadiResearch

end
