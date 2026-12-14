import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestKernel

/-!
# A finite high-level bilinear inequality

Two families of packet sums above height τ are tested by reproducing
projections at level r ≪ τ / (number of subcaps per family). The cost per
subcap I and partner screen L has three parts:
  |I|³/r², residual non-permutation additive energy, and pairs in the
  intersection of the two difference supports. No asymptotics, hidden
  hypotheses of independence or averaging over random coefficients.
-/

/- CrestPacket -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι : Type*}

open scoped Classical in
def matchSet (I : Finset ι) (ν : ι → Γ) :=
  I.offDiag.filter (fun p => ν p.1=ν p.2)

open scoped Classical in
def activeSet (I : Finset ι) (ν : ι → Γ) (P : Γ → Prop) :=
  I.filter (fun i => P (ν i))

def delta (ν : ι → Γ) (p : ι × ι) := ν p.1 - ν p.2
def anti (w : ι → ℂ) (p : ι × ι) := w p.1 * conj (w p.2)
def residual (I : Finset ι) (ν : ι → Γ) := matchSet I.offDiag (delta ν)
def mass (I : Finset ι) (w : ι → ℂ) := ∑ i ∈ I, ‖w i‖^2

theorem anti_unit {I : Finset ι} {w : ι → ℂ} (hw : ∀ i ∈ I,‖w i‖≤ 1)
    (p : ι × ι) (hp : p ∈ I.offDiag) : ‖anti w p‖≤ 1 := by
  obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hp
  rw [anti,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (hw _ h1) (hw _ h2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem mass_bound {I : Finset ι} {w : ι → ℂ} (hw : ∀ i ∈ I,‖w i‖≤ 1) :
    0≤ mass I w ∧ mass I w≤ I.card := by
  unfold mass
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have h := sum_le_card_nsmul I (fun i => ‖w i‖^2) 1 fun i hi =>
    pow_le_one₀ (norm_nonneg _) (hw _ hi)
  simpa using h

namespace Plane
variable (g : Plane X Γ)

def packet (I : Finset ι) (ν : ι → Γ) (w : ι → ℂ) (p : X) :=
  ∑ i ∈ I,w i * g.tone (ν i) p

theorem packet_band {I : Finset ι} {ν : ι → Γ} {S : Γ → Prop} {w : ι → ℂ}
    (h : ∀ i ∈ I,S (ν i)) : g.Band S (g.packet I ν w) :=
  Band.sum fun i hi => Band.scale (w i) (Band.atom _ (h i hi))

theorem center (I : Finset ι) (ν : ι → Γ) (w : ι → ℂ) (p : X) :
    ((power (g.packet I ν w) p-mass I w:ℝ):ℂ) = g.packet I.offDiag (delta ν) (anti w) p := by
  classical
  let F := fun ij : ι × ι => anti w ij * g.tone (delta ν ij) p
  have he : (((power (g.packet I ν w) p):ℝ):ℂ) = ∑ ij ∈ I ×ˢ I,F ij := by
    rw [power,Complex.sq_norm,←Complex.mul_conj,packet,map_sum,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F,delta,anti,g.sub,map_mul];ring
  have hd : ∑ ij ∈ I.diag, F ij = (mass I w:ℂ) := by
    rw [sum_diag,mass,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by
      simp only [F,delta,anti,sub_self,g.zero,mul_one,Complex.mul_conj,Complex.sq_norm]
  rw [Complex.ofReal_sub,he,←diag_union_offDiag,sum_union (disjoint_diag_offDiag I),hd, add_sub_cancel_left]
  rfl

theorem cross_identity (I : Finset ι) (ν : ι → Γ) (u v : ι → ℂ) :
    (∑ p ∈ g.P,g.packet I ν u p * conj (g.packet I ν v p)) =
    ∑ ij ∈ I ×ˢ I,u ij.1*conj (v ij.2)*
      (∑ p ∈ g.P,g.tone (ν ij.1) p * conj (g.tone (ν ij.2) p)) := by
  simp only [packet,map_sum,Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [sum_product,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rw [map_mul];ring

theorem cross_bound {I : Finset ι} {ν : ι → Γ} {u v : ι → ℂ} {P : Γ → Prop}
    {A : ℝ} (hA : 0≤ A)
    (hv : ∀ i ∈ I,g.good (ν i))
    (hu : ∀ i ∈ I,‖u i‖≤ A) (hw : ∀ i ∈ I,‖v i‖≤ A)
    (hp : ∀ i ∈ I,u i≠0 → v i≠0 → P (ν i)) :
    ‖∑ p ∈ g.P,g.packet I ν u p * conj (g.packet I ν v p)‖ ≤
      g.P.card*A^2*((activeSet I ν P).card+(matchSet I ν).card:ℝ) := by
  classical
  let F := fun ij : ι × ι => u ij.1*conj (v ij.2)*
      (∑ p ∈ g.P,g.tone (ν ij.1) p * conj (g.tone (ν ij.2) p))
  have hb (i) (hi : i ∈ I) (j) (hj : j ∈ I) (he : ν i=ν j) :
      ‖F (i,j)‖ ≤ g.P.card*A^2 := by
    unfold F
    dsimp only
    rw [g.basis (hv i hi) (hv j hj),ite_eq_left he,norm_mul,norm_mul,
      RCLike.norm_conj,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hu i hi) (hw j hj)
      (norm_nonneg _) hA) (by positivity)).trans_eq (by ring)
  have h1 : ∑ i ∈ I,‖F (i,i)‖ ≤ (activeSet I ν P).card*(g.P.card*A^2) := by
    have he : ∑ i ∈ activeSet I ν P,‖F (i,i)‖ = ∑ i ∈ I,‖F (i,i)‖ := by
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      by_cases hx : u i=0
      · simp [F,hx]
      have hy : v i=0 := by
        by_contra hv
        exact hn (mem_filter.mpr ⟨hi,hp i hi hx hv⟩)
      simp [F,hy]
    rw [←he,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i hi => hb i (mem_filter.mp hi).1 i (mem_filter.mp hi).1 rfl
  have h2 : ∑ ij ∈ I.offDiag,‖F ij‖ ≤ (matchSet I ν).card*(g.P.card*A^2) := by
    have he : ∑ ij ∈ matchSet I ν,‖F ij‖ = ∑ ij ∈ I.offDiag,‖F ij‖ := by
      refine sum_subset (filter_subset _ _) fun ij hij hn => ?_
      obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hij
      have hx : ν ij.1≠ν ij.2 := fun he => hn (mem_filter.mpr ⟨hij,he⟩)
      unfold F
      rw [g.orth _ _ (hv _ hi) (hv _ hj) hx,mul_zero,norm_zero]
    rw [←he,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun ij hij => ?_
    obtain ⟨hij,he⟩ := mem_filter.mp hij
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hij
    exact hb _ hi _ hj he
  rw [cross_identity]
  refine le_trans (norm_sum_le _ _) ?_
  change (∑ ij ∈ I ×ˢ I,‖F ij‖) ≤ _
  rw [←diag_union_offDiag,sum_union (disjoint_diag_offDiag I),sum_diag]
  exact (add_le_add h1 h2).trans_eq (by ring)

end Plane

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestPrice2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι : Type*} {g : Plane X Γ} {ν : ι → Γ} {w : ι → ℂ} {I : Finset ι}

namespace Plane

theorem mono_cross {F G : X → ℝ} {u v : ι → ℂ} {P : Γ → Prop} {A : ℝ}
    (hA : 0≤ A)
    (hv : ∀ i ∈ I,g.good (ν i))
    (hu : ∀ i ∈ I,‖u i‖≤ A) (hw : ∀ i ∈ I,‖v i‖≤ A)
    (hp : ∀ i ∈ I,u i≠0 → v i≠0 → P (ν i))
    (hF : ∀ p,(F p:ℂ)=g.packet I ν u p)
    (hG : ∀ p,(G p:ℂ)=g.packet I ν v p) :
    ∑ p ∈ g.P,F p*G p ≤ g.P.card*A^2*((activeSet I ν P).card+(matchSet I ν).card:ℝ) := by
  have he : ‖∑ p ∈ g.P,g.packet I ν u p * conj (g.packet I ν v p)‖ =
      |∑ p ∈ g.P,F p*G p| := by
    simp_rw [←hF,←hG,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs]
  exact (le_abs_self _).trans (le_trans (le_of_eq he.symm) (g.cross_bound hA hv hu hw hp))

theorem raw_fourth (hν : ∀ p ∈ I.offDiag,g.good (delta ν p))
    (hw : ∀ i ∈ I,‖w i‖≤ 1) :
    (∑ p ∈ g.P,‖g.packet I ν w p‖^4) ≤
      4*g.P.card*((I.card:ℝ)^2+(residual I ν).card) := by
  let F := power (g.packet I ν w) - (fun _ : X => mass I w)
  have ht : ∀ p,(F p:ℂ)=g.packet I.offDiag (delta ν) (anti w) p :=
    g.center I ν w
  have hx := mono_cross (P:=fun _ => True) zero_le_one hν (anti_unit hw) (anti_unit hw)
    (fun _ _ _ _ => trivial) ht ht
  have hs : ((activeSet I.offDiag (delta ν) (fun _ => True)).card:ℝ) ≤ (I.card:ℝ)^2 := by
    classical
    have aux (p : Γ → Prop) : activeSet I.offDiag (delta ν) p ⊆ I.offDiag := filter_subset _ _
    have he : (activeSet I.offDiag (delta ν) (fun _ => True)).card ≤ I.card*I.card :=
      (card_le_card (aux _)).trans (by rw [offDiag_card];exact Nat.sub_le _ _)
    rw [sq];exact_mod_cast he
  have hm := pow_le_pow_left₀ (mass_bound hw).1 (mass_bound hw).2 2
  have h1 (p : X) (_ : p ∈ g.P) :
      ‖g.packet I ν w p‖^4 ≤ 2*(F p*F p)+2*((I.card:ℝ)^2) := by
    have he : F p=‖g.packet I ν w p‖^2 - mass I w := rfl
    rw [he]
    linarith only [hm,sq_nonneg (‖g.packet I ν w p‖^2-2*mass I w)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  unfold residual
  linarith only [hx,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg g.P.card),
    show 0≤(g.P.card:ℝ)*(matchSet I.offDiag (delta ν)).card by positivity]

end Plane

namespace Screen
variable (k l : Screen g)

def tint (ν : ι → Γ) (w : ι → ℂ) (i : ι) := w i * (k.gain (ν i):ℂ)

theorem heat_packet {F : X → ℝ} (hν : ∀ i ∈ I,g.good (ν i))
    (hf : ∀ p,(F p:ℂ)=g.packet I ν w p) (p : X) :
    (k.heat F p:ℂ)=g.packet I ν (k.tint ν w) p := by
  have hs : (k.scale:ℂ) ≠ 0 := by exact_mod_cast k.scale_pos.ne'
  rw [heat,Complex.ofReal_div,Complex.ofReal_sum,div_eq_iff hs]
  simp only [Complex.ofReal_mul,hf,Plane.packet,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = w i * ∑ q ∈ g.P, ((‖g.wave k.C p q‖^2:ℝ):ℂ)*g.tone (ν i) q := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [eigen _ (hν _ hi) p,tint];ring

def edge (I : Finset ι) (ν : ι → Γ) :=
  activeSet I.offDiag (delta ν) (fun ξ => k.diff ξ ∧ l.diff ξ)

theorem mixed {F : X → ℝ} (hν : ∀ i ∈ I,g.good (ν i)) (hw : ∀ i ∈ I,‖w i‖≤ 1)
    (hf : ∀ p,(F p:ℂ)=g.packet I ν w p) :
    k.pair l F F ≤
    g.P.card*(256:ℝ)^2*((activeSet I ν (fun ξ => k.diff ξ ∧ l.diff ξ)).card+(matchSet I ν).card:ℝ) := by
  have hh (a : Screen g) (i) (hi : i ∈ I) : ‖a.tint ν w i‖ ≤ 256 := by
    obtain ⟨h1,h2⟩ := a.budget (ν i)
    rw [tint,norm_mul,Complex.norm_real,Real.norm_of_nonneg h1]
    exact (mul_le_mul (hw _ hi) h2 h1 zero_le_one).trans_eq (one_mul _)
  have hd (a : Screen g) (i) (hn : a.tint ν w i≠0) : a.diff (ν i) := by
    by_contra h
    exact hn (by rw [tint,a.zero_of_not_diff h,Complex.ofReal_zero,mul_zero])
  exact Plane.mono_cross (by norm_num : (0:ℝ)≤ 256) hν (hh k) (hh l)
    (fun i _ h1 h2 => ⟨hd k i h1,hd l i h2⟩) (k.heat_packet hν hf) (l.heat_packet hν hf)

theorem charged {r : ℝ} (hr : 0< r) (hν : ∀ i ∈ I.offDiag,g.good (delta ν i))
    (hw : ∀ i ∈ I,‖w i‖≤ 1) (hs : (I.card:ℝ)≤ r^2) :
    let f := power (truncate r (g.packet I ν w))
    k.pair l f f ≤ 10^6*g.P.card*
      ((I.card:ℝ)^3/r^2+(residual I ν).card+(k.edge l I ν).card) := by
  let f := power (truncate r (g.packet I ν w))
  let F := power (g.packet I ν w)
  let G := F - fun _ : X => mass I w
  have hf : ∀ p ∈ g.P,0≤ f p := fun _ _ => sq_nonneg _
  have hp : ∀ p,(G p:ℂ)=g.packet I.offDiag (delta ν) (anti w) p := g.center I ν w
  have h1 := k.mixed l hν (anti_unit hw) hp
  have hm := mass_bound hw
  have h2 : r^2*(∑ p ∈ g.P,f p) ≤ 4*g.P.card*((I.card:ℝ)^2+(residual I ν).card) := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun p _ => trim_mass hr _ p) (Plane.raw_fourth hν hw)
  have h3 : mass I w*(∑ p ∈ g.P,f p) ≤
      4*g.P.card*((I.card:ℝ)^3/r^2+(residual I ν).card) := by
    refine le_trans (mul_le_mul_of_nonneg_right hm.2 (sum_nonneg hf)) ?_
    have ha := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg I.card)
    have hb := mul_le_mul_of_nonneg_right hs
      (show 0≤(g.P.card:ℝ)*(residual I ν).card by positivity)
    field_simp
    linarith only [ha,hb]
  have h4 : k.pair l f f ≤ 131072*mass I w*(∑ p ∈ g.P,f p) + k.pair l G G :=
    k.diagonal_charge l hm.1 hf (fun p _ => trim_le _ _ p)
  dsimp only
  change k.pair l f f ≤ _
  change k.pair l G G ≤ (g.P.card:ℝ)*256^2*
    ((k.edge l I ν).card+(residual I ν).card:ℝ) at h1
  linarith only [h1,h3,h4,
    show 0≤(g.P.card:ℝ)*((I.card:ℝ)^3/r^2) by positivity,
    show 0≤(g.P.card:ℝ)*(residual I ν).card by positivity,
    show 0≤(g.P.card:ℝ)*(k.edge l I ν).card by positivity]

end Screen

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestSpread -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι κ : Type*} {g : Plane X Γ}

def touching (S : ι → Γ → Prop) (i j : ι) := ∃ n,S i n ∧ S j n
open scoped Classical in
def nearby (I : Finset ι) (S : ι → Γ → Prop) (i : ι) :=
  I.filter (touching S i)

structure Spread (g : Plane X Γ) (I : Finset ι) (S : ι → Γ → Prop) (D : ℝ) : Prop where
  count : ∀ i ∈ I,((nearby I S i).card:ℝ)≤ D
  safe : ∀ i ∈ I,∀ n,S i n → g.good n

theorem Spread.energy {I : Finset ι} {S : ι → Γ → Prop} {D : ℝ} {f : ι → X → ℂ}
    (s : Spread g I S D) (hf : ∀ i ∈ I,g.Band (S i) (f i)) :
    ∑ p ∈ g.P, ‖∑ i ∈ I,f i p‖^2 ≤ D * ∑ i ∈ I,∑ p ∈ g.P,‖f i p‖^2 := by
  classical
  let Q := fun i j => ∑ p ∈ g.P,f i p * conj (f j p)
  let E := fun i => ∑ p ∈ g.P,‖f i p‖^2
  have he : ((∑ p ∈ g.P, ‖∑ i ∈ I,f i p‖^2:ℝ):ℂ) = ∑ i ∈ I,∑ j ∈ I,Q i j := by
    simp only [Q,Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hq (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      ‖Q i j‖ ≤ (if touching S i j then E i else 0)/2+
                  (if touching S j i then E j else 0)/2 := by
    by_cases h : touching S i j
    · have hh : touching S j i := by obtain ⟨n,hn,h'⟩ := h;exact ⟨n,h',hn⟩
      rw [ite_eq_left h,ite_eq_left hh]
      unfold Q E
      refine le_trans (norm_sum_le _ _) ?_
      rw [div_eq_mul_inv,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul,RCLike.norm_conj]
      linarith only [sq_nonneg (‖f i p‖-‖f j p‖)]
    · have hn : ¬touching S j i := by
        rintro ⟨n,h1,h2⟩;exact h ⟨n,h2,h1⟩
      rw [ite_eq_right h,ite_eq_right hn]
      unfold Q
      rw [(hf i hi).orth (hf j hj) (s.safe i hi) (s.safe j hj)
        (fun n hx hy => h ⟨n,hx,hy⟩),norm_zero]
      norm_num
  have ht : ∑ i ∈ I,∑ j ∈ I,(if touching S i j then E i else 0)/2 ≤
      D*(∑ i ∈ I,E i)/2 := by
    rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    simp only [div_eq_mul_inv,←Finset.sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s.count i hi)
      (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  have ht' : ∑ i ∈ I,∑ j ∈ I,(if touching S j i then E j else 0)/2 ≤
      D*(∑ i ∈ I,E i)/2 := by rw [sum_comm];exact ht
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hn
  rw [hn]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i hi => (norm_sum_le ..).trans
    (sum_le_sum (hq i hi)))).trans ?_)
  simp only [sum_add_distrib]
  change _ ≤ D*∑ i ∈ I,E i
  linarith only [ht,ht']

namespace Screen
variable (k l : Screen g)

def choir (ξ : Γ) := ∃ α,k.hull α ∧ ∃ β,l.hull β ∧ ξ=α-β

def high (I : Finset ι) (ν : ι → Γ) (w : ι → ℂ) (r : ℝ) :=
  k.pass (truncate r (g.packet I ν w))

def price (I : Finset ι) (ν : ι → Γ) (r : ℝ) :=
  (I.card:ℝ)^3/r^2+(residual I ν).card+(k.edge l I ν).card

theorem high_band {I J : Finset ι} {ν : ι → Γ} {w : ι → ℂ} {r : ℝ} :
    g.Band (k.choir l) (fun p => k.high I ν w r p * conj (l.high J ν w r p)) :=
  Plane.Band.prod (k.pass_band _) (l.pass_band _)
    (fun x hx y hy => ⟨x,hx,y,hy,rfl⟩)

theorem high_energy {I J : Finset ι} {ν : ι → Γ} {w : ι → ℂ} {r : ℝ}
    (hr : 0< r)
    (hi : ∀ i ∈ I.offDiag,g.good (delta ν i)) (hj : ∀ j ∈ J.offDiag,g.good (delta ν j))
    (hw : ∀ i ∈ I,‖w i‖≤ 1) (hw' : ∀ j ∈ J,‖w j‖≤ 1)
    (hs : (I.card:ℝ)≤ r^2) (hs' : (J.card:ℝ)≤ r^2) :
    ∑ p ∈ g.P,‖k.high I ν w r p * conj (l.high J ν w r p)‖^2 ≤
      10^6*g.P.card*(k.price l I ν r + k.price l J ν r) := by
  let f := power (truncate r (g.packet I ν w))
  let h := power (truncate r (g.packet J ν w))
  refine le_trans (b:=k.pair l f h) ?_ ?_
  · refine sum_le_sum fun p _ => ?_
    rw [norm_mul,RCLike.norm_conj,mul_pow]
    exact mul_le_mul (k.pass_sq _ _) (l.pass_sq _ _) (sq_nonneg _) (k.heat_nn
      (fun _ _ => sq_nonneg _) _)
  rw [mul_add]
  exact (k.polar_positive l (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)).trans
    (add_le_add (k.charged l hr hi hw hs) (k.charged l hr hj hw' hs'))

end Screen

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestBroad2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


variable {ι κ : Type*} {g : Plane X Γ}

structure Tiles (A : Finset κ) (I : κ → Finset ι) (ν : ι → Γ) (w : ι → ℂ)
    (K : κ → Screen g) (r τ : ℝ) : Prop where
  cut : 0< r
  height : 0< τ
  loss : 32*(A.card:ℝ)*r ≤ τ
  size : ∀ a ∈ A,((I a).card:ℝ)≤ r^2
  unit : ∀ a ∈ A,∀ i ∈ I a,‖w i‖≤ 1
  inside : ∀ a ∈ A,∀ i ∈ I a,(K a).kept (ν i)
  valid : ∀ a ∈ A,∀ i ∈ (I a).offDiag,g.good (delta ν i)

namespace Tiles
variable {A B : Finset κ} {I : κ → Finset ι} {ν : ι → Γ} {w : ι → ℂ}
    {K : κ → Screen g} {r τ D : ℝ} (a : Tiles A I ν w K r τ)
include a

theorem usable (p : X) (h : τ≤‖∑ j ∈ A,g.packet (I j) ν w p‖) :
    τ/2≤‖∑ j ∈ A,(K j).high (I j) ν w r p‖ := by
  have h0 : ‖(∑ j ∈ A,g.packet (I j) ν w p) -
      (∑ j ∈ A,(K j).high (I j) ν w r p)‖ ≤ A.card*(16*r) := by
    rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
    exact (norm_sum_le ..).trans (sum_le_sum fun j hj =>
      (K j).trim_bound a.cut.le (g.packet_band (a.inside _ hj)) p)
  have h1 := norm_sub_norm_le (∑ j ∈ A,g.packet (I j) ν w p)
    (∑ j ∈ A,(K j).high (I j) ν w r p)
  linarith only [h0,h,h1,a.loss]

theorem broad_bound (b : Tiles B I ν w K r τ)
    (sp : Spread g (A ×ˢ B) (fun ij => (K ij.1).choir (K ij.2)) D)
    (hd : 0≤ D) {E : Finset X} (he : E ⊆ g.P)
    (ha : ∀ p ∈ E,τ ≤ ‖∑ i ∈ A,g.packet (I i) ν w p‖)
    (hb : ∀ p ∈ E,τ ≤ ‖∑ i ∈ B,g.packet (I i) ν w p‖) :
    τ^4*E.card ≤ 16*10^6*D*g.P.card*
      ∑ i ∈ A,∑ j ∈ B, ((K i).price (K j) (I i) ν r + (K i).price (K j) (I j) ν r) := by
  let F := fun (ij : κ × κ) (p : X) =>
    (K ij.1).high (I ij.1) ν w r p * conj ((K ij.2).high (I ij.2) ν w r p)
  have hs (p) (hp : p ∈ E) : (τ^2/4)^2 ≤ ‖∑ ij ∈ A ×ˢ B,F ij p‖^2 := by
    have h1 := a.usable p (ha p hp)
    have h2 := b.usable p (hb p hp)
    unfold F
    rw [sum_product]
    dsimp only
    rw [←sum_mul_sum,←map_sum,norm_mul,RCLike.norm_conj]
    apply pow_le_pow_left₀ (by positivity)
    have ht := a.height
    exact le_trans (le_of_eq (by ring : τ^2/4=(τ/2)*(τ/2)))
      (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
  have h1 := (sum_le_sum hs).trans (sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => sq_nonneg _))
  have h2 := sp.energy (f:=F) (fun _ _ => Screen.high_band _ _)
  have h3 (ij) (hij : ij ∈ A ×ˢ B) :
      (∑ p ∈ g.P,‖F ij p‖^2) ≤
      10^6*g.P.card*((K ij.1).price (K ij.2) (I ij.1) ν r +
        (K ij.1).price (K ij.2) (I ij.2) ν r) := by
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    exact Screen.high_energy _ _ a.cut (a.valid _ hi) (b.valid _ hj)
      (a.unit _ hi) (b.unit _ hj) (a.size _ hi) (b.size _ hj)
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum h3) hd))
  rw [sum_const,nsmul_eq_mul,←mul_sum,sum_product] at h4
  linarith only [h4]

end Tiles

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
