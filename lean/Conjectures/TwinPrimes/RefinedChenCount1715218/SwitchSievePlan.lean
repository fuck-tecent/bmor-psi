import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveLayer
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchMesh
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveCell
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchTriangleSymmetry

section PartSieveLayerFrame

open Real ChenSwitch BuchstabSwitching

namespace ChenTriangle.LayerPolicy

/-- A uniform mesh, normalized source angles and the payment for the two
roundings. The sieve levels themselves are contracted by 1-rho. -/
structure Frame (N X : ℕ) (ρ δ η a b c : ℝ) (v : PrimeTriple) : Prop where
  mesh : 0 < N
  large : 1 < (X:ℝ)
  lower : 0 ≤ ρ
  upper : ρ < 1
  source₁ : 2/7 ≤ a
  source₂ : 2/7 ≤ b
  source₃ : 2/7 ≤ c
  source_sum : a+b+c=1
  near₁ : |exponent X v.1-a| ≤ η
  near₂ : |exponent X v.2.1-b| ≤ η
  near₃ : |exponent X v.2.2-c| ≤ η
  margin : δ + 20/N + 2*η ≤ ρ/7

def Placed (X : ℕ) (δ : ℝ) (v : PrimeTriple) (xs : List ℕ) : Prop :=
  ∃ (lane : Fin 3) (A B C : List ℝ), (xs.map (exponent X)).Perm (A++B++C) ∧
    SieveColumns δ (exponent X (shortLane lane v).1) A.sum B.sum C.sum

def Certified (N X : ℕ) (ρ a b c L : ℝ) (xs : List ℕ) : Prop :=
  ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 3/7 ∧
    LayerSeed L t (xs.map (rep N X ρ))

variable {N X A : ℕ} {ρ δ η a b c L : ℝ} {v : PrimeTriple} {xs ys : List ℕ}

theorem exponent_list_prod (X : ℕ) (xs : List ℕ) (h : ∀ p ∈ xs, 0 < p) :
    exponent X xs.prod = (xs.map (exponent X)).sum := by
  induction xs with
  | nil => simp [exponent]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht : ∀ q ∈ xs, 0 < q := fun q hq => h _ (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons,sieve_exponent_mul hx (List.prod_pos ht),ih ht,List.map_cons,List.sum_cons]

theorem Frame.lane (h : Frame N X ρ δ η a b c v) {t : ℝ} (ht : t=a ∨ t=b ∨ t=c) :
    ∃ lane : Fin 3, |exponent X (shortLane lane v).1-t| ≤ η := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨0,h.near₁⟩
  · exact ⟨1,h.near₂⟩
  · exact ⟨2,h.near₃⟩

theorem Frame.grid (h : Frame N X ρ δ η a b c v)
    (hxs : ∀ p ∈ xs, exponent X p ≤ 1-ρ) :
    List.Forall₂ (fun x y => (1-ρ)*x ≤ y) (xs.map (rep N X ρ)) (xs.map (exponent X)) ∧
    (xs.map (exponent X)).sum ≤ (1-ρ)*(xs.map (rep N X ρ)).sum + xs.length / (N:ℝ) := by
  induction xs with
  | nil => exact ⟨.nil,by simp⟩
  | cons p xs ih =>
    obtain ⟨h₁,h₂⟩ := rep_bounds h.large h.mesh h.lower h.upper (hxs p List.mem_cons_self)
    obtain ⟨ht,hs⟩ := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    refine ⟨.cons h₁ ht,?_⟩
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_div,mul_add]
    linarith only [hs,h₂]

theorem Frame.place (h : Frame N X ρ δ η a b c v) {parity : Bool}
    (hcert : Certified N X ρ a b c L xs)
    (hlen : xs.length ≤ 4) (hxs : ∀ p ∈ xs, 0 < p ∧ exponent X p ≤ 1-ρ)
    (hA : xs.prod = A) (hpos : ∀ p ∈ ys, 0 < p) (hs : ys.Pairwise (· > ·))
    (hr : riCond parity (level X ρ L) A ys)
    (hfirst : parity=false → ∀ p ∈ ys, exponent X A + 2*exponent X p ≤ (1-ρ)*L) :
    Placed X δ v (xs++ys) := by
  obtain ⟨t,ht,hlo,hhi,hfit⟩ := hcert
  obtain ⟨lane,hlane⟩ := h.lane ht
  have hxp (p : ℕ) (hp : p ∈ xs) := (hxs _ hp).1
  have hA' : 0 < A := hA ▸ List.prod_pos hxp
  have hexp : exponent X A = (xs.map (exponent X)).sum := by
    rw [← hA,exponent_list_prod X xs hxp]
  obtain ⟨hg,he⟩ := h.grid (fun p hp => (hxs _ hp).2)
  have he' := he.trans (add_le_add_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (Nat.cast_nonneg N)) _)
  have hm : δ + 5*((↑(4:ℕ):ℝ)/N) + 2*η ≤ ρ/7 := by
    rw [← mul_div_assoc]
    norm_num
    exact h.margin
  obtain ⟨hT,h₀⟩ := rosser_tail_bounds h.large hA' hpos hs hr hfirst
  rw [hexp] at hT
  refine ⟨lane,?_⟩
  rw [List.map_append]
  exact hfit.grid_place hg he' h.lower h.upper hlo hhi hlane hm hT h₀

private theorem base_pair {x y t : ℝ}
    (h₁ : 2/7 ≤ t) (h₂ : t ≤ 1/3) (hx : x ≤ 5/24) (hy : y ≤ x) :
    LayerSeed (4/7) t [x,y] := by
  refine ⟨[x],[y],[],List.Perm.refl _,?_,Or.inr (Or.inl ?_)⟩
  · simp only [List.sum_cons,List.sum_nil,add_zero]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [List.sum_nil]
    exact le_min (by linarith) (by linarith)

theorem Frame.small_angle (h : Frame N X ρ δ η a b c v) :
    ∃ t, (t=a ∨ t=b ∨ t=c) ∧ 2/7 ≤ t ∧ t ≤ 1/3 := by
  rcases le_total a (1/3) with ha|ha
  · exact ⟨a,Or.inl rfl,h.source₁,ha⟩
  rcases le_total b (1/3) with hb|hb
  · exact ⟨b,Or.inr (Or.inl rfl),h.source₂,hb⟩
  exact ⟨c,Or.inr (Or.inr rfl),h.source₃,by linarith [h.source_sum]⟩

theorem Frame.cert_pair (h : Frame N X ρ δ η a b c v) {p q : ℕ}
    (hx : rep N X ρ p ≤ 5/24) (hy : rep N X ρ q ≤ rep N X ρ p) :
    Certified N X ρ a b c (4/7) [p,q] := by
  obtain ⟨t,ht,h₁,h₂⟩ := h.small_angle
  exact ⟨t,ht,h₁,by linarith,base_pair h₁ h₂ hx hy⟩

theorem Frame.empty (h : Frame N X ρ δ η a b c v) : Placed X δ v [] := by
  obtain ⟨t,ht,hlo,hhi⟩ := h.small_angle
  obtain ⟨lane,hl⟩ := h.lane ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  have hn : (0:ℝ) ≤ 20/N := by positivity
  refine ⟨lane,[],[],[],List.Perm.refl _,?_⟩
  rw [List.sum_nil]
  exact ⟨by linarith [h.margin,h.upper],by linarith [h.margin,h.upper],
    by linarith [h.margin,h.upper]⟩

theorem Frame.singleton (h : Frame N X ρ δ η a b c v) {p : ℕ}
    (hx : exponent X p ≤ (1-ρ)*(5/24)) : Placed X δ v [p] := by
  obtain ⟨t,ht,hlo,hhi⟩ := h.small_angle
  obtain ⟨lane,hl⟩ := h.lane ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  have hn : (0:ℝ) ≤ 20/N := by positivity
  refine ⟨lane,[exponent X p],[],[],List.Perm.refl _,?_⟩
  simp only [List.sum_cons,List.sum_nil,add_zero]
  exact ⟨by linarith [h.margin,h.upper,h.lower],by linarith [h.margin,h.upper],
    by linarith [h.margin,h.upper]⟩

end ChenTriangle.LayerPolicy

end PartSieveLayerFrame

section PartSieveLayerPacks

open Real ChenSwitch BuchstabSwitching
open scoped Classical

namespace ChenTriangle.LayerPolicy

variable {N X cut p q r s : ℕ} {ρ δ η a b c : ℝ} {v : PrimeTriple} {C : LayerPolicy}

theorem Frame.domain (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hqp : q < p) (hrq : r < q)
    (hx : exponent X p ≤ (1-ρ)*(5/24))
    (hg : guardPass (p*q) r
      (some (level X ρ (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r))))) :
    LayerDomain (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r))
      (rep N X ρ p) (rep N X ρ q) (rep N X ρ r) := by
  have hpos := sub_pos.mpr h.upper
  have hp' : exponent X p ≤ 1-ρ := hx.trans (by linarith only [hpos])
  have hq' := (sieve_exponent_mono h.large hq hqp.le).trans hp'
  have hr' := (sieve_exponent_mono h.large hr hrq.le).trans hq'
  have hx' := (rep_bounds h.large h.mesh h.lower h.upper hp').1
  have hy' := (rep_bounds h.large h.mesh h.lower h.upper hq').1
  have hz' := (rep_bounds h.large h.mesh h.lower h.upper hr').1
  have hcap := (sieve_guard_exp h.large (Nat.mul_pos hp hq) hr).mp hg
  rw [sieve_exponent_mul hp hq] at hcap
  refine ⟨hc.lower _ _ _,hc.third_le _ _ _,rep_mono h.large h.upper hq hqp.le,
    rep_mono h.large h.upper hr hrq.le,rep_nonneg _ _ _ _,
    (mul_le_mul_iff_right₀ hpos).mp (hx'.trans hx),?_⟩
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [hx',hy',hz',hcap]

theorem Frame.cert_third (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    (hd : LayerDomain (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r))
      (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)) :
    Certified N X ρ a b c (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)) [p,q,r] :=
  (hc.triple _ _ _ hd).assignment hd h.source₁ h.source₂ h.source₃ h.source_sum

theorem Frame.cert_fourth (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    (hd : LayerDomain (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r))
      (rep N X ρ p) (rep N X ρ q) (rep N X ρ r))
    (hs : 0 < s) (hsr : s < r) :
    Certified N X ρ a b c (C.fourth (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)
      (rep N X ρ s)) [p,q,r,s] := by
  have hw := rep_mono (N:=N) h.large h.upper hs hsr.le
  rcases hc.four _ _ _ _ hd hw with he|htest
  · rw [he]
    obtain ⟨t,ht,hlo,hhi,hseed⟩ := (hc.triple _ _ _ hd).assignment hd h.source₁ h.source₂
      h.source₃ h.source_sum
    exact ⟨t,ht,hlo,hhi,hseed.fourth hd.third hw⟩
  · have hle := hc.higher (rep N X ρ p) (rep N X ρ q) (rep N X ρ r) (rep N X ρ s)
    exact htest.assignment ⟨hd.lo.trans hle,hc.upper _ _ _ _,hd.order₁,hd.order₂,hd.nonneg,
      hd.first,hd.third.trans hle⟩ hw h.source₁ h.source₂ h.source₃ h.source_sum

private theorem Frame.after_three (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    {xs : List ℕ} (hpp : ∀ n ∈ p::q::r::xs, 0 < n) (hs : (p::q::r::xs).Pairwise (· > ·))
    (hx : exponent X p ≤ (1-ρ)*(5/24))
    (hg : guardPass (p*q) r
      (some (level X ρ (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)))))
    (ha : (C.afterThree N X ρ cut (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)).Accepts
      (p*q*r) false xs) :
    Placed X δ v (p::q::r::xs) := by
  obtain ⟨hp,hq,hr,hpos⟩ := by simpa only [List.forall_mem_cons] using hpp
  obtain ⟨h₁,h₂,h₃,hxs⟩ := by simpa only [List.pairwise_cons] using hs
  have hqp : q < p := h₁ q List.mem_cons_self
  have hrq : r < q := h₂ r List.mem_cons_self
  have hd := h.domain hc hp hq hr hqp hrq hx hg
  have hp' : exponent X p ≤ 1-ρ := hx.trans (by linarith only [h.upper])
  have hq' := (sieve_exponent_mono h.large hq hqp.le).trans hp'
  have hr' := (sieve_exponent_mono h.large hr hrq.le).trans hq'
  rw [afterThree,SieveRecipe.Accepts] at ha
  rcases ha with ⟨_,hri⟩|⟨s,ys,rfl,_,_,hri⟩
  · apply h.place (ys:=xs) (h.cert_third hc hd) (by simp)
      (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
          exact ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,hr,hr'⟩)
      (show [p,q,r].prod = p*q*r by simp [mul_assoc]) hpos hxs hri
    intro _ s hs
    have hcap := (sieve_guard_exp h.large (Nat.mul_pos hp hq) hr).mp hg
    rw [sieve_exponent_mul (Nat.mul_pos hp hq) hr]
    linarith only [hcap,sieve_exponent_mono h.large (hpos _ hs) (h₃ _ hs).le]
  · have hsr : s < r := h₃ s List.mem_cons_self
    have hs' := hpos _ List.mem_cons_self
    have hs'' := (sieve_exponent_mono h.large hs' hsr.le).trans hr'
    rw [SieveRecipe.Accepts] at hri
    exact h.place (ys:=ys) (h.cert_fourth hc hd hs' hsr) (by simp)
      (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
          exact ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,⟨hr,hr'⟩,hs',hs''⟩)
      (show [p,q,r,s].prod = p*q*r*s by simp [mul_assoc])
      (fun t ht => hpos t (List.mem_cons_of_mem _ ht)) (List.pairwise_cons.mp hxs).2 hri
      (by simp)

private theorem Frame.after_two (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    {xs : List ℕ} (hpp : ∀ n ∈ p::q::xs, 0 < n) (hs : (p::q::xs).Pairwise (· > ·))
    (hx : exponent X p ≤ (1-ρ)*(5/24))
    (ha : (C.afterTwo N X ρ cut (rep N X ρ p) (rep N X ρ q)).Accepts (p*q) true xs) :
    Placed X δ v (p::q::xs) := by
  rw [afterTwo,SieveRecipe.Accepts] at ha
  rcases ha with ⟨_,hri⟩|⟨r,ys,rfl,_,hg,hri⟩
  · obtain ⟨hp,hq,hpos⟩ := by simpa only [List.forall_mem_cons] using hpp
    obtain ⟨h₁,_,hxs⟩ := by simpa only [List.pairwise_cons] using hs
    have hqp : q < p := h₁ q List.mem_cons_self
    have hp' : exponent X p ≤ 1-ρ := hx.trans (by linarith only [h.upper])
    have hq' := (sieve_exponent_mono h.large hq hqp.le).trans hp'
    have hpx := (mul_le_mul_iff_right₀ (sub_pos.mpr h.upper)).mp
      ((rep_bounds h.large h.mesh h.lower h.upper hp').1.trans hx)
    exact h.place (ys:=xs) (h.cert_pair hpx (rep_mono h.large h.upper hq hqp.le))
      (by simp) (by simp [hp,hq,hp',hq'])
      (show [p,q].prod = p*q by simp) hpos hxs hri (by simp)
  · exact h.after_three hc hpp hs hx hg hri

/-- The policy covers the whole support, including the two unsplit terms
and the small prime subtrees left at the cut. -/
theorem Frame.packs (h : Frame N X ρ δ η a b c v) (hc : C.Valid a b c)
    {P : Finset ℕ} (hP : ∀ n ∈ P, 0 < n) :
    (C.recipe N X ρ cut).Packs δ X v P := by
  intro xs hx hs ha
  have hp (p : ℕ) (hm : p ∈ xs) := hP p (hx _ hm)
  change Placed X δ v xs
  rw [recipe,SieveRecipe.Accepts] at ha
  rcases ha with ⟨h₀,_⟩|⟨p,ys,rfl,_,hg,ha⟩
  · have he : xs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun n hn => (Nat.not_lt_zero n) (h₀ n hn))
    rw [he]
    exact h.empty
  have h₁ := (sieve_guard_exp (L:=(1-ρ)*(5/8)) h.large Nat.one_pos (hp _ List.mem_cons_self)).mp hg
  have h₂ : exponent X p ≤ (1-ρ)*(5/24) := by
    have hz : exponent X 1 = 0 := by simp [exponent]
    linarith only [hz,h₁]
  change (C.afterOne N X ρ cut (rep N X ρ p)).Accepts (1*p) false ys at ha
  rw [one_mul,afterOne,SieveRecipe.Accepts] at ha
  rcases ha with ⟨h₀,_⟩|⟨q,zs,rfl,_,_,ha⟩
  · have he : ys = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun n hn => (Nat.not_lt_zero n) (h₀ n hn))
    rw [he]
    exact h.singleton h₂
  · exact h.after_two hc hp hs h₂ ha

end ChenTriangle.LayerPolicy

end PartSieveLayerPacks

section PartSieveLayerCharge

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

noncomputable section

variable {X n : ℕ} {ρ u a ε : ℝ}

private theorem seed_plus {S : Finset ℕ} {μ B e e' d : ℝ} {x y : ℕ → ℝ}
    (hB : (∑ p ∈ S, chenG p) ≤ B) (he : 0 ≤ e) (hd : μ*d ≤ e')
    (h : ∀ p ∈ S, μ*x p - y p ≤ e) :
    μ*(d+∑ p ∈ S, chenG p*x p) - ∑ p ∈ S, chenG p*y p ≤ e' + B*e := by
  rw [mul_add,add_sub_assoc]
  exact add_le_add hd (sum_error hB he h)

def err₃ (a ε : ℝ) := 2*ε + (1/a)*(2*ε)
def err₂ (n : ℕ) (a ε : ℝ) := seedBound n a + 2*ε + (1/a)*err₃ a ε
def err₁ (n : ℕ) (a ε : ℝ) := seedBound n a + 2*ε + (1/a)*err₂ n a ε
def err₀ (n : ℕ) (a ε : ℝ) := seedBound n a + 2*ε + (1/a)*err₁ n a ε

theorem err_pos (n : ℕ) (ha : 0 < a) (he : 0 ≤ ε) :
    0 ≤ err₃ a ε ∧ 0 ≤ err₂ n a ε ∧ 0 ≤ err₁ n a ε := by
  unfold err₁ err₂ err₃ seedBound
  exact ⟨by positivity,by positivity,by positivity⟩

theorem Window.charge (h : Window X ρ u a) (he : Profile X ρ u a ε) (hε : 0 ≤ ε)
    {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) (N : ℕ)
    (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20)
    {p q : ℕ} (hp : p ∈ R X ρ a) (hq : q ∈ R X ρ a) :
    factor X ρ u * C.charge N X ρ (level X ρ a) (p*q) (rep N X ρ p) (rep N X ρ q)
      chenG (below (P X ρ u) q) -
      ∑ r ∈ below (R X ρ a) q, chenG r *
        C.loss N X ρ a (p*q) r (rep N X ρ p) (rep N X ρ q) ≤ err₂ n a ε := by
  have hp' := (h.mem hp).1
  have hq' := (h.mem hq).1
  have hA := Nat.mul_pos hp' hq'
  have hA' : coord X ρ (p*q) ≤ 5/12 := by
    rw [coord_mul hp' hq']
    linarith only [(h.mem hp).2.2,(h.mem hq).2.2]
  have hs := (h.seed he hn hn' hA hA').1
  have hs' : (below (P X ρ u) q).filter (· < level X ρ a) = active X ρ u a :=
    h.tail_seed hq
  have ht : (below (P X ρ u) q).filter (level X ρ a ≤ ·) = below (R X ρ a) q :=
    h.tail_primes q
  rw [LayerPolicy.charge,hs',ht,err₂]
  refine seed_plus (h.tail_mass q) (err_pos n h.pos hε).1 hs ?_
  intro r hr
  obtain ⟨hr,hrq⟩ := mem_filter.mp hr
  have hb₁ := (abs_le.mp (h.branch he hε hA hr hrq (5/8))).2
  have hb₂ := (abs_le.mp (h.branch he hε hA hr hrq
    (C.third (rep N X ρ p) (rep N X ρ q) (rep N X ρ r)))).1
  have hb₃ := h.saving he hε hc N hA hr hrq (rep N X ρ p) (rep N X ρ q)
  rw [loss,err₃,mul_sub,mul_sub]
  linarith only [hb₁,hb₂,hb₃]

theorem Window.comparison (h : Window X ρ u a) (he : Profile X ρ u a ε) (hε : 0 ≤ ε)
    {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) (N : ℕ)
    (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20) :
    factor X ρ u * C.price N X ρ (level X ρ a) chenG (P X ρ u) -
      C.surcharge N X ρ a ≤ err₀ n a ε := by
  rw [h.price,grouped,surcharge]
  simp only [h.below_cut,h.above_cut]
  have hs := (h.seed he hn hn' Nat.one_pos (by rw [coord_one]; norm_num)).1
  refine seed_plus h.mass (err_pos n h.pos hε).2.2 hs ?_
  intro p hp
  have hm := (h.seed he hn hn' (h.mem hp).1 (by linarith only [(h.mem hp).2.2])).2
  refine seed_plus (h.tail_mass p) (err_pos n h.pos hε).2.1 hm ?_
  exact fun q hq => h.charge he hε hc N hn hn' hp (mem_filter.mp hq).1

/-- The pre-sieve and every raw Rosser leaf have now been accounted for.
The only nonconstant term is the finite, signed profile surcharge. -/
theorem Window.bound (h : Window X ρ u a) (he : Profile X ρ u a ε) (hε : 0 ≤ ε)
    {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) (N : ℕ)
    (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20) :
    factor X ρ u *
      ((C.recipe N X ρ (level X ρ a)).toTree 1 true).eval true chenG (P X ρ u) ≤
      16/5 + seedCost n a + C.surcharge N X ρ a + errorCost a * ε := by
  have hm := (abs_le.mp (main_profile he (by linarith only [h.limit]))).2
  have hc' := h.comparison he hε hc N hn hn'
  have herr : err₀ n a ε + ε = seedCost n a + errorCost a * ε := by
    unfold err₀ err₁ err₂ err₃ seedCost errorCost
    ring
  rw [recipe_value (P:=P X ρ u) _ _ _ _ _ _ (fun p hp => (large_spec hp).1.pos),mul_add]
  unfold P at *
  linarith only [hm,hc',herr]

end

end ChenTriangle.LayerPolicy

end PartSieveLayerCharge

section PartSieveCellGrowth

open Filter Finset Real Dyadic2k.RI

namespace ChenTriangle

private theorem eventually_rosserExpansionCost_total (R : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r : Fin (R+1), rosserExpansionCost X r.val) ≤ (log (X:ℝ))^((R+1)^2+1) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),TwinSwitch.Sieve.rChen_cost_absorbed R 1 zero_le_one]
    with X hX hbound
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog := log_pos hx
  let m := (R+1)^2
  have hp : 0 < (X:ℝ)/(log (X:ℝ))^(m+5) := by positivity
  change (∑ r : Fin (R+1), rosserExpansionCost X r.val) ≤ (log (X:ℝ))^(m+1)
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ ≤ (X:ℝ)/(log (X:ℝ))^4 := by simpa only [m,one_mul] using hbound
    _ = _ := by
      rw [show m+5 = (m+1)+4 by omega,pow_add]
      field_simp
      rw [show m+1+4 = 5+m by omega,pow_add]

theorem eventually_rosserExpansionCost_sum (R K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {ι : Type*} (I : Finset ι) (degree : ι → ℕ),
      I.card ≤ K → (∀ i ∈ I, degree i ≤ R) →
      ∑ i ∈ I, rosserExpansionCost X (degree i) ≤ (K:ℝ)*(log (X:ℝ))^((R+1)^2+1) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_rosserExpansionCost_total R]
    with X hX hall
  intro ι I degree hI hdegree
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog := log_pos hx
  let m := (R+1)^2
  have hnonneg (r : Fin (R+1)) : 0 ≤ rosserExpansionCost X r.val := by
    unfold rosserExpansionCost
    have := Real.log_natCast_nonneg (rosserGridModulus X r.val)
    positivity
  have hsingle (r : ℕ) (hr : r ≤ R) :
      rosserExpansionCost X r ≤ (log (X:ℝ))^(m+1) := by
    let j : Fin (R+1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hh : rosserExpansionCost X j.val ≤ (∑ k : Fin (R+1), rosserExpansionCost X k.val) :=
      single_le_sum (f := fun k : Fin (R+1) => rosserExpansionCost X k.val)
        (fun k _ => hnonneg k) (mem_univ j)
    exact hh.trans hall
  calc
    _ ≤ ∑ _i ∈ I, (log (X:ℝ))^(m+1) := sum_le_sum fun i hi => hsingle _ (hdegree i hi)
    _ = (I.card:ℝ)*(log (X:ℝ))^(m+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

end ChenTriangle

end PartSieveCellGrowth

section PartSieveTrianglePayload

open Filter Finset Real ChenSwitch

namespace ChenTriangle

/-- One legal source node, including the order of the three primes. -/
structure Triangle where
  n : ℕ
  i : PrimeTriple
  pos : 0 < n
  valid : TriangleIndex n i

def Triangle.Contains (cell : Triangle) (X : ℕ) (w : PrimeTriple) :=
  triangleContains cell.n cell.i (exponent X w.1) (exponent X w.2.1)

theorem Triangle.angle {cell : Triangle} {ρ : ℝ} {X : ℕ} {i w : PrimeTriple}
    (hρ : 1 < ρ) (hX : 1 < X) (hi : i.1 < i.2.1) (hj : i.2.1 < i.2.2)
    (hw : w ∈ geoBox ρ i) (hwin : InWindow X 0 w) (hc : cell.Contains X w) :
    ∃ box : AngleCell, HasAngle box X w := by
  obtain ⟨hr,hs,ht,rfl⟩ := (mem_geoBox hρ).mp hw
  have hrs : w.1 < w.2.1 := lt_of_not_ge fun h => hi.not_ge (geoKey_mono hρ hs.pos h)
  have hst : w.2.1 < w.2.2 := lt_of_not_ge fun h => hj.not_ge (geoKey_mono hρ ht.pos h)
  have hlo : X^2 ≤ w.1^7 := by
    have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
    have he := (le_div_iff₀ (log_pos hX')).mp
      ((cell.valid.node_bounds cell.pos).1.trans hc.1.1)
    have hr' : 0 < (w.1:ℝ) := Nat.cast_pos.mpr hr.pos
    have hl : (X:ℝ)^2 ≤ (w.1:ℝ)^7 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      norm_num
      linarith only [he]
    exact_mod_cast hl
  have hhi : w.1*w.2.1^2 < X := by
    have hmul : 2*2 ≤ w.1*w.2.1 := Nat.mul_le_mul hr.two_le hs.two_le
    have h := (Nat.mul_le_mul_left (w.1*w.2.1) hst).trans hwin.2.1
    rw [Nat.mul_succ,mul_assoc,← sq] at h
    omega
  obtain ⟨ha,ha',v,hv,hb⟩ := angle_of_switch hX hr.pos hrs hlo hhi
  exact ⟨⟨2/7,1/3,0,1,le_rfl,by norm_num,le_rfl,le_rfl,by norm_num,le_rfl⟩,
    v,⟨⟨ha,ha'.le⟩,hv⟩,hb⟩

def Triangle.Payload (cell : Triangle) (K : ℝ) : Prop :=
  ∀ (ρ η : ℝ), 1 < ρ → ρ ≤ 101/100 → 0 < η →
    ∃ (margin u C : ℝ) (B L : ℕ),
      2/10^8 ≤ margin ∧ margin ≤ 1 ∧ 0 < u ∧
      ∀ᶠ X : ℕ in atTop, ∀ i w : PrimeTriple, i.1 < i.2.1 → i.2.1 < i.2.2 →
        w ∈ geoBox ρ i → InWindow X 0 w → cell.Contains X w →
        ∀ err : ℝ, 0 ≤ err → CellColumnTest ρ margin u B X i w err →
          ((geoSelected ρ i).card:ℝ) ≤
            (geoBox ρ i).card*((K+η)*(2*ChenCore.twinConst)/log X) + (C*(log X)^L)*err

theorem Triangle.Payload.upper {cell : Triangle} {K : ℝ} (hPayload : cell.Payload K) :
    TriangleSieveUpper cell.n cell.i K := by
  intro ρ η hρ hρ' hη
  obtain ⟨margin,u,C,B,L,hm₀,hm₁,hu,hPay⟩ := hPayload ρ η hρ hρ' hη
  obtain ⟨D,hD,hTest⟩ := eventually_cellColumnTest (L+9) B hρ hρ' hm₀ hm₁ hu
  filter_upwards [hPay,hTest,eventually_box_error_budget L C D,eventually_gt_atTop (1:ℕ)]
    with X hPay hTest hErr hX
  intro i h₁ h₂ hi
  obtain ⟨w,hw,hWin,hAngle⟩ := hi
  obtain ⟨box,hbox⟩ := Triangle.angle (cell:=cell) hρ hX h₁ h₂ hw hWin hAngle
  let err := D*(X:ℝ)/(log (X:ℝ))^(L+9)
  have h := hPay i w h₁ h₂ hw hWin hAngle err (by dsimp [err]; positivity)
    (hTest box i w hw hWin hbox)
  exact h.trans (add_le_add_right hErr _)

end ChenTriangle

end PartSieveTrianglePayload

section PartSievePlan

open Filter Finset Real ChenSwitch ChenCore BuchstabSwitching Dyadic2k.RI
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle

/-- A signed table on a fixed source cell. Every scale in the table uses
the original X. Only the column estimate changes to a local scale. -/
def SignedCellPlan (cell : Triangle) (K : ℝ) : Prop :=
  ∀ (ρ η : ℝ), 1 < ρ → ρ ≤ 101/100 → 0 < η →
    ∃ δ u₀ : ℝ, 2/10^8 < δ ∧ 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∃ R L : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i w : PrimeTriple, i.1 < i.2.1 → i.2.1 < i.2.2 →
        w ∈ geoBox ρ i → InWindow X 0 w → cell.Contains X w →
        ∃ (z : ℝ) (F : PathFamily),
          (X:ℝ)^u ≤ z ∧ z ≤ (X:ℝ)^(28/100:ℝ) ∧ F.Valid X R L (largePrimes X u z) ∧
          F.Fits δ X w ∧
          (∀ m, sieveSetIndicator (largePrimes X u z) m ≤ F.value (hitDiv m)) ∧
          sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) * F.value chenG ≤
            (K+η)*(2*twinConst)/log X

private theorem seed_cost_le {K η v m w scale : ℝ} (hK : 0 ≤ K)
    (hη : 0 < η) (hv : 0 ≤ v) (hs : 0 ≤ scale)
    (hm : v ≤ m) (hm' : m ≤ v * (1+(η/2)/(K+η/2))) (hw : v*w ≤ (K+η/2)*scale) :
    m*w ≤ (K+η)*scale := by
  have hk : 0 < K+η/2 := by positivity
  rcases le_total 0 w with h|h
  · calc
      _ ≤ v * (1+(η/2)/(K+η/2))*w := mul_le_mul_of_nonneg_right hm' h
      _ = (1+(η/2)/(K+η/2))*(v*w) := by ring
      _ ≤ (1+(η/2)/(K+η/2))*((K+η/2)*scale) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by field_simp; ring
  · exact (mul_nonpos_of_nonneg_of_nonpos (hv.trans hm) h).trans (by positivity)

theorem SignedCellPlan.payload {cell : Triangle} {K : ℝ}
    (h : SignedCellPlan cell K) (hK : 0 ≤ K) : cell.Payload K := by
  intro ρ η hρ hρ' hη
  let m : ℝ := 2/10^8
  obtain ⟨δ,u₀,hδ,hu₀,hplan⟩ := h ρ (η/2) hρ hρ' (by positivity)
  let ε := (δ-m)/8
  have hε : 0 < ε := div_pos (sub_pos.mpr hδ) (by norm_num)
  have hmargin : m+8*ε ≤ δ := by dsimp [ε]; linarith
  let e := (η/2)/(K+η/2)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨v₀,hv₀,hseed⟩ := eventually_smallPair (qCap:=ε/2) (by positivity) he
  obtain ⟨u,hu,hsmall⟩ := exists_between (lt_min hu₀ hv₀)
  obtain ⟨R,L,hrows⟩ := hplan u ⟨hu,hsmall.trans_le (min_le_left _ _)⟩
  have htwo := ((tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((2:ℝ)^R))
  refine ⟨m,u,(L:ℝ),R+1,(R+1)^2+1,le_rfl,by norm_num [m],hu,?_⟩
  filter_upwards [hrows,hseed u ⟨hu,hsmall.trans_le (min_le_right _ _)⟩,htwo,
    eventually_gt_atTop (1:ℕ),eventually_source_room hρ,
    eventually_rosserExpansionCost_sum R L] with X hrows hseed h₂ hX hroom hgrowth
  intro i w hi₁ hi₂ hw hwin ha err herr htest
  obtain ⟨z,F,hz,hz',hv,hf,hhit,hmain⟩ := hrows i w hi₁ hi₂ hw hwin ha
  obtain ⟨lo,hi,hpair⟩ := hseed
  let U := ⌊(X:ℝ)^(ε/2)⌋₊
  let Q := siftPrimes 2 1 ((X:ℝ)^u)
  let P := largePrimes X u z
  let I := geoPrimes ρ i.1
  let J := geoLong ρ i
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  obtain ⟨box,hbox⟩ := Triangle.angle hρ hX hi₁ hi₂ hw hwin ha
  have hroom' := hroom hw hwin hbox hz'
  have huP : Q ∪ P = siftPrimes 2 1 z := small_large_union hz
  have hmin : ∀ a ∈ I, ∀ b ∈ J, 2 < a*b ∧ ∀ p ∈ Q ∪ P, p < a*b-2 := by
    rw [huP]
    exact hroom'.1
  have hcop : ∀ p ∈ Q ∪ P, boxAllowed (I ∪ J) p := by
    rw [huP]
    exact hroom'.2
  have hzX : z ≤ X := hz'.trans ((Real.rpow_le_rpow_of_exponent_le hX'.le
    (by norm_num : (28/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p ∧ (X:ℝ)^u ≤ p ∧ p ≤ X := by
    have h := large_spec hp
    exact ⟨h.1,h.2.1,(mem_filter.mp hp).2,by exact_mod_cast (h.2.2.le.trans hzX)⟩
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime := (mem_filter.mp hp).2.1
  have hcap : (U:ℝ) ≤ (X:ℝ)^(ε/2) := Nat.floor_le (by positivity)
  have hpack := hf.capacity hv (fun p hp => (hP p hp).1.pos) hX' hρ hw hi₁ hi₂
    htest hε.le hmargin hcap h₂
  have hmass : oddTotientMass U hi * F.value chenG ≤ (K+η)*(2*twinConst)/log X := by
    rw [mul_div_assoc] at hmain ⊢
    exact seed_cost_le hK hη (V_pos Q).le
      (div_nonneg (mul_nonneg (by norm_num) twinConst_pos.le) (Real.log_natCast_nonneg _))
      hpair.mass.2.2.1 hpair.mass.2.1 hmain
  have hcost := hgrowth F.terms (fun j => (F.row j).rank) hv.length hv.rank
  have hupper := PathFamily.prime_card_le hv hX herr le_rfl hP hQ (small_large_disjoint X u z)
    hmin hcop hpair.upperPrimes (fun d hd => (hpair.support d hd).2)
    (fun d => (hpair.bounded d).2) (fun n hn => (hpair.pointwise n hn).2) hhit hmass hcost hpack
  rw [geo_selected_eq hρ hi₂,geo_card_eq hρ hi₂] at hupper
  exact hupper

theorem SignedCellPlan.upper {cell : Triangle} {K : ℝ}
    (h : SignedCellPlan cell K) (hK : 0 ≤ K) : TriangleSieveUpper cell.n cell.i K :=
  (h.payload hK).upper

end ChenTriangle

end PartSievePlan

section PartSieveRecipePlan

open Filter Finset Real ChenSwitch ChenCore BuchstabSwitching Dyadic2k.RI
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle

/-- A finite cell strategy. All cutoffs and decisions may depend on the
cell and the original scale. A uniform bound on the number of nodes suffices. -/
def RecipeCellPlan (cell : Triangle) (K : ℝ) : Prop :=
  ∀ (ρ η : ℝ), 1 < ρ → ρ ≤ 101/100 → 0 < η →
    ∃ δ u₀ : ℝ, 2/10^8 < δ ∧ 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i w : PrimeTriple, i.1 < i.2.1 → i.2.1 < i.2.2 →
        w ∈ geoBox ρ i → InWindow X 0 w → cell.Contains X w →
        ∃ (z : ℝ) (T : SieveRecipe),
          (X:ℝ)^u ≤ z ∧ z ≤ (X:ℝ)^(28/100:ℝ) ∧ T.slots ≤ B ∧
          T.Levels X ∧ T.Packs δ X w (largePrimes X u z) ∧
          sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) *
            (T.toTree 1 true).eval true chenG (largePrimes X u z) ≤
              (K+η)*(2*twinConst)/log X

theorem RecipeCellPlan.signed {cell : Triangle} {K : ℝ}
    (h : RecipeCellPlan cell K) : SignedCellPlan cell K := by
  intro ρ η hρ hρ' hη
  obtain ⟨δ,u₀,hδ,hu₀,h₀⟩ := h ρ η hρ hρ' hη
  refine ⟨δ,u₀,hδ,hu₀,?_⟩
  intro u hu
  obtain ⟨B,hB⟩ := h₀ u hu
  let k := ⌈1/u⌉₊
  have hu' := hu.1
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have huk : 1 ≤ u*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hu').mp (Nat.le_ceil _)
  refine ⟨(k+1)*B,(k+1)*B,?_⟩
  filter_upwards [hB,eventually_gt_atTop (1:ℕ)] with X hB hX
  intro i w hi₁ hi₂ hw hwin ha
  obtain ⟨z,T,hz,hz',hn,hl,hpack,hprice⟩ := hB i w hi₁ hi₂ hw hwin ha
  have hX' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hsize : (X:ℝ) ≤ ((X:ℝ)^u)^k := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (X:ℝ))]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hX'.le huk)
  let P := largePrimes X u z
  have hP : ∀ p ∈ P, 1 ≤ p ∧ (X:ℝ)^u ≤ p :=
    fun p hp => ⟨(large_spec hp).1.pos,(mem_filter.mp hp).2⟩
  have hs := SieveRecipe.compile_represents
    (Real.rpow_pos_of_pos (zero_lt_one.trans hX') u) hk hsize hl hP
  have hv := (SieveRecipe.compile_valid hl k true P).mono
    (Nat.mul_le_mul_left _ hn) (Nat.mul_le_mul_left _ hn) Subset.rfl
  exact ⟨z,T.compile k true P,hz,hz',hv,hpack.fits hl k,
    hs.upper_hits (fun p hp => (hP p hp).1),by rw [hs _]; exact hprice⟩

theorem RecipeCellPlan.upper {cell : Triangle} {K : ℝ}
    (h : RecipeCellPlan cell K) (hK : 0 ≤ K) : TriangleSieveUpper cell.n cell.i K :=
  h.signed.upper hK

end ChenTriangle

end PartSieveRecipePlan

section PartSieveLayerPlan

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

/-- A certificate in terms only of normalized exponents and finite prime
sums. The strategy, including the mesh, may be refined as the tolerance
decreases. The same mesh is used across all X for a fixed tolerance. -/
def Plan (cell : Triangle) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ ρ a : ℝ) (n N : ℕ), 2/10^8 < δ ∧
    0 ≤ ρ ∧ ρ < 1 ∧ 0 < a ∧ a ≤ 1/20 ∧ 2 ≤ n ∧ (n:ℝ)*a ≤ 3/20 ∧
    ∀ base : ℝ, 1 < base → ∀ᶠ X : ℕ in atTop, ∀ i v : PrimeTriple,
      v ∈ geoBox base i → InWindow X 0 v → cell.Contains X v →
      ∃ (η a₁ a₂ a₃ : ℝ) (C : LayerPolicy), Frame N X ρ δ η a₁ a₂ a₃ v ∧ C.Valid a₁ a₂ a₃ ∧
        16/5 + seedCost n a + C.surcharge N X ρ a ≤ (1-ρ)*(K+ε)

theorem factor_bound {X : ℕ} {ρ u W B : ℝ} (hX : 1 < (X:ℝ)) (hρ : ρ < 1)
    (h : factor X ρ u * W ≤ (1-ρ)*B) :
    sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) * W ≤ B*(2*twinConst)/log X := by
  have h₁ := sub_pos.mpr hρ
  have h₂ := Real.log_pos hX
  have h₃ : 0 < 2*twinConst := mul_pos (by norm_num) twinConst_pos
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ h₃,mul_assoc (1-ρ) B] at h
  rw [le_div_iff₀ h₂]
  apply (mul_le_mul_iff_right₀ h₁).mp
  exact le_trans (by apply le_of_eq; ring) h

theorem Plan.recipe {cell : Triangle} {K : ℝ} (ht : Plan cell K) : RecipeCellPlan cell K := by
  intro base ε hbase _ hε
  obtain ⟨δ,ρ,a,n,N,hδ,hρ,hρ',ha,ha',hn,hn',hplan⟩ := ht (ε/2) (by positivity)
  have h₁ := sub_pos.mpr hρ'
  have hb : 0 < errorCost a := by unfold errorCost; positivity
  let e := (1-ρ)*(ε/2)/errorCost a
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨u₀,hu₀,hu⟩ := eventually_profile hρ' ha he
  refine ⟨δ,min u₀ ((1-ρ)*a),hδ,lt_min hu₀ (mul_pos h₁ ha),?_⟩
  intro u hu'
  have hu₁ := hu'.2.trans_le (min_le_left _ _)
  have hu₂ := hu'.2.trans_le (min_le_right _ _)
  refine ⟨1+(N+1)*(1+(N+1)*(1+(N+1)*(1+(N+1)))),?_⟩
  filter_upwards [hplan base hbase,hu u ⟨hu'.1,hu₁⟩,eventually_window hρ' hu₂.le ha ha'] with X hplan he' hw
  intro i v _ _ hbox hv hc
  obtain ⟨η,a₁,a₂,a₃,C,hf,hC,hs⟩ := hplan i v hbox hv hc
  have hz : (X:ℝ)^u ≤ start X ρ (5/24) := Real.rpow_le_rpow_of_exponent_le hw.large.le
    (hu₂.le.trans (mul_le_mul_of_nonneg_left (by linarith) h₁.le))
  have hz' : start X ρ (5/24) ≤ (X:ℝ)^(28/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hw.large.le (by linarith)
  refine ⟨start X ρ (5/24),C.recipe N X ρ (level X ρ a),hz,hz',
    (recipe_slots _ _ _ _ _).le,hC.levels hw.large hρ hρ',
    hf.packs hC (fun p hp => (large_spec hp).1.pos),?_⟩
  apply factor_bound hw.large hρ'
  exact (hw.bound he' he.le hC N hn hn').trans (by
    have heq : errorCost a * e = (1-ρ)*(ε/2) := mul_div_cancel₀ _ hb.ne'
    linarith only [hs,heq])

theorem Plan.upper {cell : Triangle} {K : ℝ} (ht : Plan cell K) (hK : 0 ≤ K) :
    TriangleSieveUpper cell.n cell.i K :=
  ht.recipe.upper hK

end ChenTriangle.LayerPolicy

end PartSieveLayerPlan

section PartSieveMeshPlan

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

variable {X N lo hi n A : ℕ} {ρ a δ d ε K : ℝ} {j : PrimeTriple} {C : LayerPolicy}

theorem eventually_frame (hN : 0 < N) (hA : 0 < A) (hj : TriangleIndex A j)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d)
    (hm : δ + 20/N + 2*(2/A+d) ≤ ρ/7) {base : ℝ} (hb : 1 < base) :
    ∀ᶠ X : ℕ in atTop, ∀ i v : PrimeTriple, v ∈ geoBox base i → InWindow X 0 v →
      triangleContains A j (exponent X v.1) (exponent X v.2.1) →
      Frame N X ρ δ (2/A+d) (nodeExponent A j.1)
        (nodeExponent A j.2.1) (nodeExponent A j.2.2) v := by
  filter_upwards [geoTriangleExponentBounds hb hd,eventually_gt_atTop (1:ℕ)] with X he hX
  intro i v hv hw ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := he 0 A i j v v hA hj hv hw ha hv
  rw [nodeExponent_add_one] at h₂ h₄
  obtain ⟨hl₁,hl₂,hl₃,_⟩ := hj.node_bounds hA
  have h₇ : (0:ℝ) ≤ 1/A := by positivity
  have h₈ : (2:ℝ)/A = 2*(1/A) := by ring
  refine ⟨hN,by exact_mod_cast hX,hρ,hρ',hl₁,hl₂,hl₃,hj.node_sum hA,?_,?_,?_,hm⟩
  all_goals rw [abs_le]; constructor <;> linarith

theorem plan_of_grid (m : Mesh N lo hi a) (hA : 0 < A) (hj : TriangleIndex A j)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20)
    (hm : 2/10^8 + 4/A + 20/N < ρ/7)
    (hc : C.Valid (nodeExponent A j.1) (nodeExponent A j.2.1) (nodeExponent A j.2.2))
    (hs : ∀ᶠ X : ℕ in atTop, C.surcharge N X ρ a ≤ C.gridSurcharge N lo hi + ε)
    (hk : 16/5 + seedCost n a + C.gridSurcharge N lo hi + ε ≤ (1-ρ)*K) :
    Plan ⟨A,j,hA,hj⟩ K := by
  intro η hη
  let d : ℝ := (ρ/7-(2/10^8+4/A+20/N))/3
  have hd : 0 < d := div_pos (sub_pos.mpr hm) (by norm_num)
  let δ : ℝ := 2/10^8 + d
  have hδ : 2/10^8 < δ := lt_add_of_pos_right _ hd
  have hm' : δ + 20/N + 2*(2/A+d) ≤ ρ/7 := by
    dsimp [δ,d]
    apply le_of_eq
    ring
  refine ⟨δ,ρ,a,n,N,hδ,hρ,hρ',m.apos,m.limit,hn,hn',?_⟩
  intro base hb
  filter_upwards [eventually_frame m.size hA hj hρ hρ' hd hm' hb,hs] with X hf hs
  intro i v hv hw ha
  refine ⟨_,_,_,_,C,hf i v hv hw ha,hc,?_⟩
  have hl := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη.le : K ≤ K+η) (sub_pos.mpr hρ').le
  exact le_trans (by linarith only [hk,hs]) hl

/-- A single scale and tolerance work for all angle nodes and all
admissible choices of the third and fourth levels. -/
theorem eventually_triangle_upper (ha : 0 < a) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hε : 0 < ε)
    (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20) :
    ∀ᶠ N : ℕ in atTop, ∀ lo hi : ℕ, Mesh N lo hi a →
      ∀ A : ℕ, 0 < A → ∀ j ∈ triangleIndices A,
      2/10^8 + 4/A + 20/N < ρ/7 →
      ∀ C : LayerPolicy, C.Valid (nodeExponent A j.1)
        (nodeExponent A j.2.1) (nodeExponent A j.2.2) →
      ∀ K : ℝ, 0 ≤ K → 16/5 + seedCost n a + C.gridSurcharge N lo hi + ε ≤ (1-ρ)*K →
        TriangleSieveUpper A j K := by
  filter_upwards [eventually_grid ha hρ' hε] with N hN
  intro lo hi m A hA j hj hm C hc K hK hk
  have hs := (hN lo hi m).mono fun _ h => h _ _ _ C hc
  exact (plan_of_grid m hA (mem_triangleIndices.mp hj) hρ hρ' hn hn' hm hc hs hk).upper hK

end ChenTriangle.LayerPolicy

end PartSieveMeshPlan
