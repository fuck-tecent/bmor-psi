import Conjectures.Goldbach.EstermannAlmostAllPolylog

open Filter Topology

namespace Dense535Aux

private def exc (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun n => 4 ≤ n ∧ Even n ∧
    ((Finset.range (n + 1)).filter (fun i => i.Prime ∧ (n - i).Prime)).card = 0)

-- Avoid a finite union of translates of the density-zero exceptional set
-- while keeping the base point in a fixed progression.
private lemma shifts (hdens : Tendsto (fun X : ℕ => ((exc X).card : ℝ) / (X : ℝ))
      atTop (𝓝 0))
    (b d L : ℕ) (hb : 4 ≤ b) (hbe : Even b) (hd : 0 < d) (hde : Even d) :
    ∃ t : ℕ, 0 < t ∧ ∀ j : ℕ, j ≤ L → Even j →
      ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a + c = b + d*t + j := by
  classical
  let K := b + d + L
  have hK : 0 < K := by unfold K; omega
  have hlim := hdens.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / ((K : ℝ) * ((L : ℝ) + 1))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlim
  let M := N + 1
  let X := K * M
  have hM : 0 < M := Nat.succ_pos _
  have hX : N ≤ X := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left M hK)
  have hXpos : 0 < X := Nat.mul_pos hK hM
  have hs : (L + 1) * (exc X).card < M := by
    have he := hN X hX
    change ((exc X).card : ℝ) / (X : ℝ) < 1 / ((K : ℝ) * ((L : ℝ) + 1)) at he
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at he
    have hi : (exc X).card * (K * (L + 1)) < X := by exact_mod_cast he
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    rw [show K * ((L + 1) * (exc X).card) = (exc X).card * (K * (L + 1)) by ring]
    exact hi
  let A (j : ℕ) := (Finset.Icc 1 M).filter (fun t => b + d*t + j ∈ exc X)
  have hA (j : ℕ) : (A j).card ≤ (exc X).card := by
    apply Finset.card_le_card_of_injOn (fun t => b + d*t + j)
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · intro t ht s hs h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (Nat.add_right_cancel h))
  have hcard : ((Finset.range (L + 1)).biUnion A).card < (Finset.Icc 1 M).card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    calc
      _ ≤ ∑ _j ∈ Finset.range (L + 1), (exc X).card := Finset.sum_le_sum (fun j _ => hA j)
      _ = (L + 1) * (exc X).card := by simp
      _ < (Finset.Icc 1 M).card := by simpa using hs
  obtain ⟨t, ht, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have ht' := Finset.mem_Icc.mp ht
  refine ⟨t, ht'.1, ?_⟩
  intro j hj hje
  have hne : b + d*t + j ∉ exc X := by
    intro h
    exact hgood (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨ht, h⟩⟩)
  have hle : b + d*t + j ≤ X := by
    unfold X K
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.le_mul_of_pos_right b hM) (Nat.mul_le_mul_left d ht'.2))
      (hj.trans (Nat.le_mul_of_pos_right L hM))
  let n := b + d*t + j
  have hpos : 0 < ((Finset.range (n + 1)).filter
      (fun i => i.Prime ∧ (n - i).Prime)).card := by
    apply Nat.pos_of_ne_zero
    intro ha
    exact hne (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
      (hbe.add (hde.mul_right t)).add hje, ha⟩)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨ha, hap, hcp⟩ := Finset.mem_filter.mp ha
  exact ⟨a, n - a, hap, hcp, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))⟩

end Dense535Aux

-- The long step forces every forbidden complement, and every midpoint,
-- to have an explicitly smaller nontrivial divisor.
theorem dense535 (p : ℕ) : ∃ B : ℕ, 2 < B ∧ 3 ∣ B ∧ Even B ∧
    ∀ j : ℕ, j ≤ p+6 → Even j →
      ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ p+7 < a ∧ a < b ∧ a+b=B+j := by
  classical
  let x := 6 * (p + 10)
  let F := Nat.factorial (x + (p + 6))
  have hx : 4 ≤ x := by unfold x; omega
  have hxe : Even x := by unfold x; exact (show Even 6 by decide).mul_right _
  have hF : 0 < F := Nat.factorial_pos _
  have hd : 0 < 6 * F := by omega
  have hde : Even (6 * F) := (show Even 6 by decide).mul_right _
  obtain ⟨t, ht, h⟩ := Dense535Aux.shifts
    Conjectures.Goldbach.EstermannAlmostAllPolylog.2 x (6 * F) (p + 6) hx hxe hd hde
  have hFt : 0 < F*t := Nat.mul_pos hF ht
  refine ⟨x + 6 * F * t, by omega, ?_, hxe.add (hde.mul_right t), ?_⟩
  · exact ⟨2 * (p + 10) + 2 * F * t, by unfold x; ring⟩
  intro j hj hje
  obtain ⟨a, b, ha, hb, he⟩ := h j hj hje
  rw [Nat.mul_assoc] at he
  have hlarge (i c : ℕ) (hc : c.Prime) (heq : i+c=x+6*(F*t)+j) : p+7 < i := by
    by_contra! hi
    let w := x + j - i
    have hbase : p + 10 ≤ x := by unfold x; omega
    have hw : 2 ≤ w := by unfold w; omega
    have hdw : w ∣ F := Nat.dvd_factorial (by omega) (by unfold w; omega)
    have hc' : c = w + 6 * (F*t) := by unfold w; omega
    have hwc : w ∣ c := by
      rw [hc']
      exact dvd_add (dvd_refl w) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdw t) 6)
    exact Nat.not_prime_of_dvd_of_lt hwc hw (by omega) hc
  have hne : a ≠ b := by
    intro heq
    obtain ⟨w, hw⟩ := hxe.add hje
    have hw2 : 2 ≤ w := by omega
    have hdw : w ∣ F := Nat.dvd_factorial (by omega) (by omega)
    have haw : a = w + 3 * (F*t) := by omega
    have hwc : w ∣ a := by
      rw [haw]
      exact dvd_add (dvd_refl w) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdw t) 3)
    exact Nat.not_prime_of_dvd_of_lt hwc hw2 (by omega) ha
  rw [Nat.mul_assoc]
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨a, b, ha, hb, hlarge a b hb he, hab, he⟩
  · rw [add_comm a b] at he
    exact ⟨b, a, hb, ha, hlarge b a ha he, hba, he⟩

private def pairAt (p B j x y : ℕ) :=
  Nat.Prime x ∧ Nat.Prime y ∧ p + 7 < x ∧ x < y ∧ x + y = B + j

private theorem mod3ne {x : ℕ} (h : Nat.Prime x) (u : 3 < x) : x % 3 ≠ 0 := by
  intro eq
  have := (Nat.prime_def_lt.mp h).2 3 u (Nat.dvd_of_mod_eq_zero eq)
  omega

private theorem apart {p B i j a b x y t : ℕ} (A : pairAt p B i a b)
    (D : pairAt p B j x y) (hB : 3 ∣ B)
    (hi : i % 3 ≠ 0) (hj : j % 3 ≠ 0) (hij : i % 3 ≠ j % 3)
    (ht : 3 < t) (htp : t ≤ p+7) :
    Disjoint ({t,a,b} : Finset ℕ) ({3,x,y} : Finset ℕ) := by
  obtain ⟨pa,pb,la,ab,ea⟩ := A
  obtain ⟨px,py,lx,xy,ex⟩ := D
  have n1 := mod3ne pa (by omega)
  have n2 := mod3ne pb (by omega)
  have n3 := mod3ne px (by omega)
  have n4 := mod3ne py (by omega)
  have aux : a % 3=b % 3 ∧ x % 3=y % 3 ∧ a % 3≠x % 3 := by omega
  apply Finset.disjoint_left.mpr
  intro r hr hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
  rcases hr with rfl|rfl|rfl <;> rcases hs with e|e|e <;> subst_vars <;> omega

theorem Conjectures.Goldbach.AlgfGringDisjointTernaryAffineRigidity : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
    (∀ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ,
      p₁.Prime → p₂.Prime → p₃.Prime → q₁.Prime → q₂.Prime → q₃.Prime →
      Odd p₁ → Odd p₂ → Odd p₃ → Odd q₁ → Odd q₂ → Odd q₃ →
      p₁ < p₂ → p₂ < p₃ → q₁ < q₂ → q₂ < q₃ →
      Disjoint ({p₁, p₂, p₃} : Finset ℕ) ({q₁, q₂, q₃} : Finset ℕ) →
      p₁ + p₂ + p₃ = q₁ + q₂ + q₃ →
      g p₁ + g p₂ + g p₃ = g q₁ + g q₂ + g q₃) →
    ∀ p : ℕ, p.Prime → Odd p →
      g p = g 3 + (((p - 3) / 2 : ℕ) : ℤ) • (g 5 - g 3)) := by
  classical
  intro H inst g h p hp op
  have g1 := h 3 11 23 5 13 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := h 7 13 19 5 11 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let d := g 5 - g 3
  have g7 : g 7 = g 3 + 2 • d := by
    calc
      g 7 = (g 3 + g 11 + g 23) + (g 7 + g 13 + g 19) - (g 3 + g 11 + g 23 + g 13 + g 19) := by abel
      _ = _ := by nth_rw 1 [g1, g2]; unfold d; abel
  have pp := hp.two_le
  obtain ⟨z,hz⟩ := op
  by_cases he : p=3
  · rw [he];norm_num
  have p3 := mod3ne hp (by omega)
  obtain ⟨B,_,hB,_,R⟩ := dense535 p
  have cmp (t i j a b x y : ℕ) (ht : t.Prime) (ht3 : 3 < t) (htp : t ≤ p+7)
      (A : pairAt p B i a b) (D : pairAt p B j x y)
      (hi : i % 3 ≠ 0) (hj : j % 3 ≠ 0) (hij : i % 3 ≠ j % 3)
      (E : t + i = 3 + j) : g t + (g a + g b) = g 3 + (g x + g y) := by
    have dj := apart A D hB hi hj hij ht3 htp
    obtain ⟨pa,pb,la,ab,ea⟩ := A
    obtain ⟨px,py,lx,xy,ex⟩ := D
    rw [← add_assoc, ← add_assoc]
    exact h t a b 3 x y ht pa pb (by decide) px py
      (ht.odd_of_ne_two (by omega)) (pa.odd_of_ne_two (by omega)) (pb.odd_of_ne_two (by omega))
      (by decide) (px.odd_of_ne_two (by omega)) (py.odd_of_ne_two (by omega))
      (by omega) ab (by omega) xy dj (by omega)
  obtain ⟨a₀,b₀,A₀⟩ : ∃ a b, pairAt p B 2 a b := R 2 (by omega) (by decide)
  let c := g a₀ + g b₀ - d
  have values (j : ℕ) (hj : j ≤ p+6) (je : Even j) (jm : j % 3 ≠ 0) :
      ∃ x y, pairAt p B j x y ∧ g x + g y = c + ((j/2 : ℕ) : ℤ) • d := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨v,ev⟩ := je
      by_cases j2 : j = 2
      · rw [j2]
        refine ⟨a₀,b₀,A₀,?_⟩
        norm_num [c]
      obtain ⟨x,y,D⟩ : ∃ x y, pairAt p B j x y := R j hj ⟨v,ev⟩
      refine ⟨x,y,D,?_⟩
      by_cases j1 : j % 3=1
      · obtain ⟨a,b,A,V⟩ := ih (j-2) (by omega) (by omega) (⟨v-1,by omega⟩) (by omega)
        have eq := cmp 5 (j-2) j a b x y (by decide) (by decide) (by omega)
          A D (by omega) jm (by omega) (by omega)
        apply add_left_cancel (a := g 3)
        rw [←eq, V,show ((j/2:ℕ):ℤ) = (((j-2)/2:ℕ):ℤ) + 1 by omega,add_smul,one_smul]
        unfold d
        abel
      · obtain ⟨a,b,A,V⟩ := ih (j-4) (by omega) (by omega) (⟨v-2,by omega⟩) (by omega)
        have eq := cmp 7 (j-4) j a b x y (by decide) (by decide) (by omega)
          A D (by omega) jm (by omega) (by omega)
        apply add_left_cancel (a := g 3)
        rw [←eq, V, g7, show ((j/2:ℕ):ℤ) = (((j-4)/2:ℕ):ℤ) + 2 by omega,add_smul]
        norm_num [two_smul]
        abel
  let i : ℕ := if p % 3 = 1 then 4 else 2
  let j := i+p-3
  have hi : i=2 ∧ p % 3=2 ∨ i=4 ∧ p % 3=1 := by unfold i;split <;> omega
  have ej : j=i+p-3 := rfl
  obtain ⟨a,b,A,U⟩ := values i (by omega) (⟨i/2,by omega⟩) (by omega)
  obtain ⟨x,y,D,V⟩ := values j (by omega) (⟨j/2,by omega⟩) (by omega)
  have eq := cmp p i j a b x y hp (by omega) (by omega) A D (by omega) (by omega)
    (by omega) (by omega)
  apply add_right_cancel (b := g a + g b)
  rw [eq, U, V, show ((j/2:ℕ):ℤ)= ((i/2:ℕ):ℤ) + (((p-3)/2:ℕ):ℤ) by omega,add_smul]
  unfold d
  abel

