import Conjectures.Erdos.MerelRosatiAnnihilator.MrBound
import Conjectures.Erdos.MerelRosatiAnnihilator.MrFactor
import Conjectures.Erdos.MerelRosatiAnnihilator.MrAlg

namespace MrBridge

theorem restrict {A : Type*} [AddCommGroup A] (Z T : A →+ A) (v : A)
    (ht : ∀ x, Z (T x) = Z x) (hv : Z v = 0)
    (B : A → ℤ) (q : ℕ) (hq : 0 < q)
    (h0 : B 0 = 0) (hnn : ∀ x, 0 ≤ B x)
    (hpos : ∀ x, Z x = 0 → B x = 0 → x = 0)
    (heven : ∀ x, Z x = 0 → B (-x) = B x)
    (hpar : ∀ x y, Z x = 0 → Z y = 0 → B (x+y) + B (x-y) = 2*B x + 2*B y)
    (hT : ∀ x, Z x = 0 → B (T x) = (q:ℤ) * B x)
    (P : Polynomial ℤ) (hm : P.Monic)
    (hd : ∀ n : ℕ, n.Coprime q → ∃ u, Z u = 0 ∧ n • u - T u = orbit T v P) :
    ∃ Q : Polynomial ℤ, Q.Monic ∧ orbit T v Q = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z Q = 0 → ‖z‖ = Real.sqrt (q:ℝ) := by
  let t : Z.ker →+ Z.ker := (T.comp Z.ker.subtype).codRestrict Z.ker
    (fun x => (ht x).trans x.property)
  let w : Z.ker := ⟨v, hv⟩
  let b : Z.ker → ℤ := fun x => B x
  have hp (x : Z.ker) (hx : x ≠ 0) : 0 < b x :=
    lt_of_le_of_ne (hnn x) fun h => hx (Subtype.ext (hpos x x.property h.symm))
  have he (x : Z.ker) : b (-x) = b x := heven x x.property
  have hpa (x y : Z.ker) : b (x+y) + b (x-y) = 2*b x + 2*b y :=
    hpar x y x.property y.property
  have hs (x : Z.ker) : b (t x) = (q:ℤ) * b x := hT x x.property
  have embed (R : Polynomial ℤ) : Z.ker.subtype (orbit t w R) = orbit T v R :=
    orbit_map t w R Z.ker.subtype T (fun _ => rfl)
  have hz : orbit t w P = 0 := by
    apply vanish t b q hq h0 hp hpa hs
    intro n hn
    obtain ⟨u,hu,hu'⟩ := hd n hn
    refine ⟨⟨u,hu⟩, Subtype.ext ?_⟩
    exact hu'.trans (embed P).symm
  obtain ⟨Q,hQ,hz',hr⟩ := MrAlg.annihilator t w b q hq hp he hpa hs P hm hz
  refine ⟨Q,hQ,?_,hr⟩
  change orbit t w Q = 0 at hz'
  rw [← embed, hz', map_zero]

end MrBridge
