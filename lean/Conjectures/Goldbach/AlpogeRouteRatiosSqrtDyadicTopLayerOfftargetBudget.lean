import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerSelectorTail
open Finset Real
namespace DyadicOfftarget
theorem group {d:ℕ} (off:ℕ×ℕ→ℝ) (cap:ℕ→ℝ) (ho:∀ p,0≤off p) (hc:∀ k,0≤cap k)
    (hs:Summable cap) (hd:∀ p,off p≠0 → d∣p.1+p.2)
    (hb:∀ k,(∑ p∈HasAntidiagonal.antidiagonal (k*d), off p)≤cap k) :
    Summable off ∧ (∑' p,off p) ≤ ∑' k,cap k := by
  classical
  have H (s:Finset (ℕ×ℕ)) : (∑ p∈s,off p) ≤ ∑' k,cap k := by
    let u := s.filter (fun p=>off p≠0)
    let idx := fun p:ℕ×ℕ => (p.1+p.2)/d
    let t := u.image idx
    have he : (∑ p∈u,off p)=∑ p∈s,off p := sum_subset (filter_subset _ _) (by
      intro p hp hh;by_contra h;exact hh (mem_filter.mpr ⟨hp,h⟩))
    rw [←he,←sum_fiberwise_of_maps_to (g:=idx) (t:=t) (fun p hp=>mem_image_of_mem _ hp)]
    calc
      _ ≤ ∑ k∈t,cap k := by
        apply sum_le_sum;intro k _
        apply le_trans _ (hb k)
        apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _=>ho p)
        intro p hp
        obtain ⟨hpu,hk⟩ := mem_filter.mp hp
        have hh := hd p (mem_filter.mp hpu).2
        exact HasAntidiagonal.mem_antidiagonal.mpr (by rw [←hk];exact (Nat.div_mul_cancel hh).symm)
      _ ≤ _ := hs.sum_le_tsum _ (fun k _=>hc k)
  have hs' := summable_of_sum_le (f:=off) ho H
  exact ⟨hs',hs'.tsum_le_of_sum_le H⟩
end DyadicOfftarget
set_option maxRecDepth 3000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerOfftargetBudget : (by
  classical
  exact
    let sincWeight := fun (r : ℝ) => Real.sinc (Real.pi*(r-1))^2
    let radial := fun (r : ℝ) => r^66*Real.exp (84*(1-r))*sincWeight r/4
    let Λ := ArithmeticFunction.vonMangoldt
    let pairMass := fun (s : ℕ) => ∑ n ∈ Finset.range (s+1), Λ n*Λ (s-n)
    let weight := fun (N n m : ℕ) (η : ℝ) =>
      let x := (n : ℝ)/(N : ℝ)
      let y := (m : ℝ)/(N : ℝ)
      let r := x+y
      let anchor := fun t : ℕ => if t = 0 then (0 : ℝ) else 1-(t : ℝ)^(η-5/2)
      Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*sincWeight r*
        Λ n*Λ m*anchor n*anchor m
    ∀ (N : ℕ), 4 ≤ N → 4 ∣ N →
      ∀ (η B : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ B →
      let d := N/2
      (∀ k : ℕ, 0 < k → k ≠ 2 →
        pairMass (k*d) ≤ B*(max (1 : ℝ) ((k : ℝ)/2))*((k*d : ℕ) : ℝ)) →
      let off := fun p : ℕ × ℕ =>
        if d ∣ p.1+p.2 ∧ p.1+p.2 ≠ N ∧ N.Coprime (p.1*p.2)
        then weight N p.1 p.2 η else 0
      Summable off ∧
      ((d.totient : ℝ)/((N : ℝ)*(N.totient : ℝ)))*(∑' p : ℕ × ℕ, off p) ≤ B/400) := by
  classical
  intro sincWeight radial vm pairMass weight N hN h4 η B hη hη' hB d hyp off
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hdn : 2*d=N := by dsimp only [d];omega
  have hdpos : 0<d := by omega
  have hde : Even d := by rw [even_iff_two_dvd];dsimp only [d];omega
  have hφ : N.totient=2*d.totient := hdn ▸ Nat.totient_two_mul_of_even hde
  have hdφ : 0<(d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
  let f := fun k:ℕ => if k=0 ∨ k=2 then 0 else radial ((k:ℝ)/2)*max 1 ((k:ℝ)/2)
  have ht : Summable f ∧ (∑' k,f k)≤1/400 := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerSelectorTail
  let A := fun n:ℕ => if n=0 then (0:ℝ) else 1-(n:ℝ)^(η-5/2)
  have ha (n:ℕ) : 0≤A n ∧ A n≤1 := by
    by_cases hn:n=0
    · simp [A,hn]
    have hn' : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have hp := rpow_le_one_of_one_le_of_nonpos hn' (show η-5/2≤0 by linarith)
    simp only [A,if_neg hn];constructor <;> linarith [rpow_nonneg (by linarith : (0:ℝ) ≤ n) (η-5/2)]
  have hpos (p:ℕ×ℕ) : 0≤off p := by
    dsimp only [off];split_ifs
    · change 0 ≤ _*_*_*(_^2)*vm p.1*vm p.2*A p.1*A p.2
      have := (ha p.1).1;have := (ha p.2).1
      dsimp only [vm];positivity
    · exact le_rfl
  let c := 2*(N:ℝ)*B
  have hc : 0≤c := by dsimp only [c];positivity
  have hcap (k:ℕ) : 0≤c*f k := by
    apply mul_nonneg hc
    dsimp only [f];split_ifs
    · exact le_rfl
    · dsimp only [radial,sincWeight];positivity
  have hdiv (p:ℕ×ℕ) (hp:off p≠0) : d∣p.1+p.2 := by
    dsimp only [off] at hp;split_ifs at hp with h
    · exact h.1
    · contradiction
  have hsum (k:ℕ) : (∑ p∈HasAntidiagonal.antidiagonal (k*d),off p) ≤ c*f k := by
    by_cases hk:k=0 ∨ k=2
    · rw [show f k=0 by simp [f,hk],mul_zero]
      apply sum_nonpos
      intro p hp
      have h := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases hk with rfl|rfl
      · have h1 : p.1=0 := by omega
        have h2 : p.2=0 := by omega
        simp [off,h1,h2,weight,vm]
      · simp [off,h,hdn]
    let r := (k:ℝ)/2
    let v := (r/2)*r^64*exp (84*(1-r))*sincWeight r
    have hr : 0≤r := by dsimp only [r];positivity
    have hv : 0≤v := by dsimp only [v,sincWeight];positivity
    have hkr : ((k*d:ℕ):ℝ)=r*N := by
      have hcast : 2*(d:ℝ)=N := by exact_mod_cast hdn
      push_cast;dsimp only [r];rw [←hcast];ring
    have heach (p:ℕ×ℕ) (hp:p∈HasAntidiagonal.antidiagonal (k*d)) :
        off p ≤ v*(vm p.1*vm p.2) := by
      let x := (p.1:ℝ)/N
      let y := (p.2:ℝ)/N
      have hxy : x+y=r := by
        have he : (p.1:ℝ)+(p.2:ℝ)=(k*d:ℕ) := by exact_mod_cast HasAntidiagonal.mem_antidiagonal.mp hp
        dsimp only [x,y];rw [←add_div,he,hkr,mul_div_cancel_right₀ _ hNr.ne']
      have hs : sqrt (x*y) ≤ r/2 := (sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),congrArg (fun z:ℝ=>z^2) hxy])
      have hvm1 : 0≤vm p.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hvm2 : 0≤vm p.2 := ArithmeticFunction.vonMangoldt_nonneg
      dsimp only [off];split_ifs
      · change sqrt (x*y)*(x+y)^64*exp (84*(1-(x+y)))*sincWeight (x+y)*vm p.1*vm p.2*A p.1*A p.2 ≤ _
        rw [hxy]
        calc
          _ ≤ (r/2)*r^64*exp (84*(1-r))*sincWeight r*vm p.1*vm p.2*1*1 := by
            have := (ha p.1).1; have := (ha p.2).1
            have : 0 ≤ sincWeight r := sq_nonneg _
            gcongr <;> first | exact (ha _).2 | assumption
          _ = _ := by dsimp only [v];ring
      · positivity
    have h := sum_le_sum heach
    rw [←mul_sum,Nat.sum_antidiagonal_eq_sum_range_succ (fun n m=>vm n*vm m)] at h
    have H := mul_le_mul_of_nonneg_left (hyp k (by omega) (by omega)) hv
    change v*pairMass (k*d) ≤ v*(B*max 1 r*((k*d:ℕ):ℝ)) at H
    rw [hkr] at H
    calc
      _ ≤ v*pairMass (k*d) := h
      _ ≤ _ := H
      _ = c*f k := by
        simp only [f,if_neg hk,radial,c,v];change _ = 2*(N:ℝ)*B*(r^66*_*_/4*max 1 r)
        ring
  obtain ⟨hS,h⟩ := DyadicOfftarget.group off (fun k=>c*f k) hpos hcap (ht.1.mul_left c) hdiv hsum
  rw [tsum_mul_left] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left ht.2 hc)
  have hcoeff : (d.totient:ℝ)/((N:ℝ)*N.totient)=1/(2*(N:ℝ)) := by rw [hφ];push_cast;field_simp
  refine ⟨hS,?_⟩
  rw [hcoeff,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  dsimp only [c] at h'
  linarith only [h']
