import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part012Lists
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part094Span
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part128List
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part144NormalForm
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part160Endpoint
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part170ErrorBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Incompatibility
section

/-!
# Clash

Given signs and assuming connectivity for the signed shifts,
`GivesProbes` would violate tensor price. We build the
characteristic-zero data thanks to the estimated cost for composed
transport. Then we get decodability as the aspects, split and decoding
can be obtained at any sufficiently large prime supplied with
certificates.

This clashes with `NoTransport` as soon as we're tall enough.
To arrange this, we take `T` large enough that it's possible to select
a sufficiently large compatible `q` and also that probe heights beat
dimensions.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt NumberField
open HorizontalPacket Filter OAI.LinearAlgebra
open Real
open OAI.NumberTheory.ABC.Assembly (Fits)

variable {σ : Scale} {K : Type} [Field K] [NumberField K]

section Height

open Asymptotics

private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1 : ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)

private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : TransportPrice.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD

end Height

variable {s d : ℕ} [NeZero s] [NeZero d] {Axis : Type} [Fintype Axis]
  {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
  {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
  {shape : Shape d s}

section

variable {T q : ℕ} {P : Families d s}
  (net : Network σ H y P q) (fit : Fits σ T q)
  (probes : ProbeData K σ) (scaled : ∀ i, probes.h i = T * H i) (hH : ∀ i, 1 ≤ H i)

open Classical in
/-- Build characteristic-zero data. Parameters: network, compatibility
`fit` of T and q, probes, height scaling, and input height lower bound. -/
private def build : TransportPrice.Data K σ where
  toProbeData := probes
  D := net.D
  Minus := net.Minus
  Plus := net.Plus
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.minus_log
  size_plus := net.plus_log
  R i j := net.leg i j * net.via
  det_ne i j := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
  small i j y' x v := by
    refine (((net.leg_good i j).row.mul net.via_good.row).entry_le v y' x).trans ?_
    rw [scaled, exp_le_exp]
    apply (net.cheap i).trans
    have := σ.n_pos
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = σ.zeta * (σ.gamma * σ.n * q * H i) := by ring
      _ ≤ _ := by
        gcongr
        · exact σ.zeta_pos.le
        · exact zero_le_one.trans (hH i)
        · exact fit.lo

private theorem decodable
    (hd : d ≤ σ.S)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (strong : P.Strong shape σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red) :
    (build net fit probes scaled hH).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode mom expr hd fit robust net.hub probes
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (build net fit probes scaled hH).Residue p :=
    .mk (W.base.comp red) (P p).V (P p).B (packet_aspect hd (strong p)) (P p).π
      (fun m => (P p).F (Unitriangular.map red (net.start m)))
      (fun i j m => (P p).F (Unitriangular.map red (net.hub m * central d (y i j))))
      (fun _ => (P p).left_inv _) (fun _ _ _ => (P p).left_inv _)
      (split red) (dec red cert)
  exact ⟨inst, witness, sz⟩

end

/-- The no-transport theorem precludes probes given polynomial-size
networks for the signed shifts. -/
theorem clash (price : TransportPrice.NoTransport) (pack : HorizontalPacket.RobustPacketExistence)
    (hs : 2 ≤ s) (hd : d ≤ σ.S) (hH : ∀ i, 1 ≤ H i)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (conn : Connected σ H y shape) :
    ¬ GivesProbes σ s z H := by
  obtain ⟨h₀, price⟩ := price σ
  obtain ⟨e, nets⟩ := conn
  have packets := pack shape hs σ.a σ.a_pos σ.a_le
  have joint := Assembly.eventually_fit σ (packets.and nets)
  rintro ⟨u, probes⟩
  obtain ⟨T, ⟨d', hd', hr, hc, certs⟩, ⟨q, fit, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2 * e)))).exists
  obtain ⟨net, sz⟩ := make P strong
  refine price K _ ?_ (decodable net fit d' hd' hH hd mom expr strong robust certs)
  refine high _ hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left fit.q_le e)
  · intro i
    change (T : ℝ) ≤ d'.h i
    rw [hd']
    exact le_mul_of_one_le_right (by positivity) (hH i)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Extension
section

/-!
# Extension of an encoding

The obstruction uses varying fields of origin for grid shifts. Transfer an
encoding to the joint ambient number field in which probing and transport
are performed.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField MvPolynomial Encoding
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem extend (f : 𝓞 L →+* 𝓞 K) :
    ∃ g : L →+* K, ∀ x : 𝓞 L, g x = f x := by
  let h := (algebraMap (𝓞 K) K).comp f
  have hh : ∀ x : Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰, IsUnit (h x) := by
    rintro ⟨x, hx⟩
    change IsUnit (h x)
    obtain ⟨n, hn, rfl⟩ := hx
    rw [eq_intCast, map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  exact ⟨IsLocalization.lift hh, IsLocalization.lift_eq hh⟩

/-- Extend field preserving an encoding at the original cost. -/
theorem encoded_map {s r : ℕ} {y : 𝓞 L} {J B : ℝ} (hy : Encoded s r y J B)
    (f : 𝓞 L →+* 𝓞 K) : Encoded s r (f y) J B := by
  obtain ⟨g, hg⟩ := extend f
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, a, ha, hj⟩ := hy
  refine ⟨D, hs, H, hl, hu, p, hd, hn, fun i => g (a i), ?_, ?_⟩
  · intro i
    obtain ⟨b, c, hc, e, arch⟩ := ha i
    refine ⟨f b, f c, ?_, ?_, ?_⟩
    · have h : (c : L) ≠ 0 := fun he => hc (Subtype.ext he)
      have hf : (f c : K) ≠ 0 := by rw [← hg]; exact (map_ne_zero g).mpr h
      exact fun he => hf (by rw [he]; rfl)
    · rw [← hg, ← hg, ← map_mul, e]
    · intro v
      let w := InfinitePlace.mk (v.embedding.comp g)
      rw [← hg, ← hg, ← v.norm_embedding_eq, ← v.norm_embedding_eq]
      exact arch w
  · intro α hα
    rw [Subsingleton.elim (Int.castRingHom K) (g.comp (Int.castRingHom L)),
      ← hg, ← map_eval₂Hom, hj α hα]
    split <;> simp

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

end
end
