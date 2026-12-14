import Conjectures.Goldbach.FcxBelow.HighProof
namespace Fcx

structure CaseData (x a y b z c : ℕ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  ha : 2 ≤ a
  hb : 2 ≤ b
  hc : 2 ≤ c
  hxB : x^a ≤ B
  hyB : y^b ≤ B
  hzB : z^c ≤ B
  hyp : a*b+b*c+c*a < a*b*c
  co : (x^a).Coprime (y^b)
  wrong : bad (x^a) (y^b) (z^c)

variable {x a y b z c : ℕ}
theorem CaseData.flip (d : CaseData x a y b z c) : CaseData y b x a z c := by
  refine ⟨d.hy,d.hx,d.hz,d.hb,d.ha,d.hc,d.hyB,d.hxB,d.hzB,?_,d.co.symm,bad_flip d.wrong⟩
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using d.hyp

theorem CaseData.rev (d : CaseData x a y b z c) : CaseData x a z c y b := by
  refine ⟨d.hx,d.hz,d.hy,d.ha,d.hc,d.hb,d.hxB,d.hzB,d.hyB,?_,bad_cop d.wrong d.co,bad_rev d.wrong⟩
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using d.hyp

theorem CaseData.sorted (d : CaseData x a y b z c) (hs : suite) (hab : a ≤ b) (hbc : b ≤ c) :
    False := by
  have ha := d.ha
  have ht := d.hyp
  have hyz := d.flip.rev.co
  have hb : 3 ≤ b := by
    by_contra! h
    have h1 : a = 2 := by omega
    have h2 : b = 2 := by omega
    rw [h1,h2] at ht; omega
  have hc : 4 ≤ c := by
    by_contra! h
    have h1 : b = 3 := by omega
    have h2 : c = 3 := by omega
    rw [h1,h2] at ht; omega
  by_cases h : a ≤ 3
  · refine run_all hs ha h hb hbc hc ?_ d.hx d.hy d.hz d.hyB d.hzB hyz d.wrong
    intro he he'
    rw [he,he'] at ht; omega
  by_cases h4 : a = 4
  · subst a
    have he : x^4 = (x^2)^2 := pow_mul x 2 2
    exact run_all hs (show 2 ≤ 2 by decide) (by decide) hb hbc hc (by omega)
      (Nat.pow_pos d.hx : 0 < x^2) d.hy d.hz d.hyB d.hzB hyz (by rw [← he]; exact d.wrong)
  have mx := pool_mem d.hx (show 5 ≤ a by omega) (by decide) d.hxB
  have my := pool_mem d.hy (show 5 ≤ b by omega) (by decide) d.hyB
  have mz := pool_mem d.hz (show 5 ≤ c by omega) (by decide) d.hzB
  rcases d.wrong with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
  · exact high_no my mz (he ▸ mx) hyz
  · exact high_no mx mz (he ▸ my) d.rev.co
  · exact high_no mx my (he ▸ mz) d.co

theorem CaseData.impossible (d : CaseData x a y b z c) (hs : suite) : False := by
  rcases le_total a b with hab|hab
  · rcases le_total b c with hbc|hbc
    · exact d.sorted hs hab hbc
    rcases le_total a c with hac|hac
    · exact d.rev.sorted hs hac hbc
    exact d.rev.flip.sorted hs hac hab
  · rcases le_total a c with hac|hac
    · exact d.flip.sorted hs hab hac
    rcases le_total b c with hbc|hbc
    · exact d.flip.rev.sorted hs hbc hac
    exact d.flip.rev.flip.sorted hs hbc hab

theorem finish (hs : suite) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ht : a*b+b*c+c*a < a*b*c)
    (hco : x.Coprime y) (hxy : x^a ≤ y^b) (he : x^a + y^b = z^c)
    (hzB : z^c ≤ B) : (x^a,y^b,z^c) ∈ table := by
  by_contra hn
  have bad0 : bad (x^a) (y^b) (z^c) := by
    refine .inr (.inr ⟨he.symm,?_⟩)
    simp [good,min_eq_left hxy,max_eq_right hxy,hn]
  exact CaseData.impossible ⟨hx,hy,hz,ha,hb,hc,by omega,by omega,hzB,ht,hco.pow a b,bad0⟩ hs
