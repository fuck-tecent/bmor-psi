import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitFirst

/-! Rewrite the product of the two moduli and split the residual phase on the prescribed residues. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


variable {y z t : ℕ} {S r : ℝ}

def spin (a : ℤ) (g e d i j : ℕ) (h : ℤ) : ℂ :=
  ch (((-(a*h):ℤ):ZMod d) * (((g*(e*i)*j:ℕ)):ZMod d)⁻¹)

def wavelet (M Q n d m e g s : ℕ) (a Δ : ℤ) (S r : ℝ)
    (θ : ℤ → ℂ) (h : ℤ) (t z : ℕ) : ℂ :=
  θ h * (slice S r (alpha M Q g h) (beta a n Q g h) (t/C s Q g) (z/U Q g e) *
    ch ((((a*Δ)*h:ℤ):ZMod t)*((D d m e:ZMod t)*z)⁻¹))

def gain (M Q g : ℕ) : ℂ := (((M:ℝ)*g/(Q:ℝ)^2):ℝ)

private theorem spin_eq {i j : ℕ} (hi : z ≡ i [MOD J c d]) (hj : t ≡ j [MOD J c d])
    (a : ℤ) (g e : ℕ) (h : ℤ) :
    spin a g e d i j h =
    ch (((-(a*h):ℤ):ZMod d) * (((g*(e*z)*t:ℕ)):ZMod d)⁻¹) := by
  have h₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hi.of_dvd (dvd_mul_left d c))
  have h₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hj.of_dvd (dvd_mul_left d c))
  simp only [spin,Nat.cast_mul,h₁,h₂]

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem spin_norm (i j : ℕ) (h : ℤ) : ‖spin a g e d i j h‖ = 1 := by
  let : NeZero d := ⟨p.pos.2.2.1.ne'⟩
  exact ch_norm _

theorem v_eq (y : ℕ) : ((s*y:ℕ):ℝ)/C s Q g = ((g*y:ℕ):ℝ)/Q := by
  have := p.pos.2.2.2
  have := p.glo
  have := p.qpos
  unfold C
  push_cast
  field_simp

theorem u_eq (z : ℕ) : (z:ℝ)/U Q g e = ((g*(e*z):ℕ):ℝ)/Q := by
  have := p.glo
  have := p.elo
  have := p.qpos
  unfold U
  push_cast
  field_simp

theorem turn {l : ℤ} {i j : ℕ} (h : ℤ) (hs : 0 < S) (hr : r ≤ 2)
    (hz : 0 < z) (hy : 0 < y) (ht : t = s*y)
    (hi : z ≡ i [MOD J c d]) (hj : t ≡ j [MOD J c d])
    (hdt : d.Coprime t) (hx : (g*(e*z)).Coprime d) (ht' : (m*(e*z)).Coprime t)
    (h₁ : ((g*(e*z):ℕ):ℤ) ∣ l*n-a) (h₂ : ((g*y:ℕ):ℤ) ∣ l*m-a) :
    band Q S r (g*(e*z)) * band Q S r (g*y) *
      ((((M:ℝ)/(g*(e*z)*y:ℕ)):ℝ):ℂ) * term1 M (g*(e*z)*y) l h =
    gain M Q g * wavelet M Q n d m e g s a Δ S r (spin a g e d i j) h t z := by
  have hphase := phase h p.glo (mul_pos p.elo hz) hy p.pos.1 p.diff p.split ht hdt hx ht' h₁ h₂
  have hg := p.glo
  have he := p.elo
  have hn := p.pos.1
  have hQ := p.qpos
  have hv : (t:ℝ)/C s Q g = (↑(g*y:ℕ):ℝ)/Q := ht ▸ p.v_eq y
  have hk : d*(m*(e*z)) = D d m e*z := by rw [D]; ring
  have h₃ : a*h*Δ = a*Δ*h := by ring
  rw [term1,Nat.cast_mul (g*(e*z)) y,Nat.cast_mul g (e*z),hphase,wavelet,
    spin_eq hi hj,slice_eq hs hr,hv,p.u_eq,hk,Nat.cast_mul (D d m e),h₃]
  rw [band,band,gain,alpha,beta]
  have hα : (h:ℝ)*M*g/(Q:ℝ)^2/((((g*(e*z):ℕ):ℝ)/Q)*(((g*y:ℕ):ℝ)/Q)) =
       h*M/((g:ℝ)*(e*z:ℕ)*y) := by push_cast; field_simp
  have hβ : (h:ℝ)*a*g/((n:ℝ)*(Q:ℝ)^2)/((((g*(e*z):ℕ):ℝ)/Q)*(((g*y:ℕ):ℝ)/Q)) =
       h*a/((g:ℝ)*(e*z:ℕ)*y*n) := by push_cast; field_simp
  have hγ : (M:ℝ)/((g:ℝ)*(e*z:ℕ)*y) =
      (M:ℝ)*g/(Q:ℝ)^2/((((g*(e*z):ℕ):ℝ)/Q)*(((g*y:ℕ):ℝ)/Q)) := by
    push_cast; field_simp
  rw [hα,hβ,hγ,Complex.ofReal_div ((M:ℝ)*g/(Q:ℝ)^2)]
  ring

end Frame

end TDAP.Complete
end
