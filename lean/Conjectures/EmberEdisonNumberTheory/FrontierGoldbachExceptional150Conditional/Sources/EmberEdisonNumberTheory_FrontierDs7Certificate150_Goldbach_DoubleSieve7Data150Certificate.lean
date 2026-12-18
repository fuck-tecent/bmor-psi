import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7Data150Assemble
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD2_Goldbach_DoubleSieve7Data150DegreeChargeD2
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD3_Goldbach_DoubleSieve7Data150DegreeChargeD3
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD4_Goldbach_DoubleSieve7Data150DegreeChargeD4
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD5_Goldbach_DoubleSieve7Data150DegreeChargeD5
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD7_Goldbach_DoubleSieve7Data150DegreeChargeD7

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150Certificate (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open MeasureTheory
noncomputable section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150_degree_prices : w150DegreePrices := by
  intro n h1 h6 b hb
  interval_cases n
  · exact w150D2Charge_bounds hb
  · exact w150D3Charge_bounds hb
  · exact w150D4Charge_bounds hb
  · exact w150D5Charge_bounds hb
  · exact w150D6Charge_bounds hb
  · exact w150D7Charge_bounds hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem small150_degree_peaks : small150DegreePeaks := by
  intro k h2 h7 u hu
  interval_cases k
  · have h := w150D2Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])
  · have h := w150D3Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])
  · have h := w150D4Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])
  · have h := w150D5Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])
  · have h := w150D6Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])
  · have h := w150D7Charge_terminal hu
    exact h.trans (by norm_num [small150, fiveWitness])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem small150_means : small150Means :=
  small150_means_of_degree_prices w150_degree_prices

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem small150_terminal : small150.state.terminalBound small150.terminalSlot small150.peak
    small150.leftGrid.openType small150.rightGrid.openType :=
  small150_terminal_of_degree_peaks small150_degree_peaks

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem small150_certificate : DS7.Certificate small150 :=
  small150_certificate_of_checks small150_means small150_terminal

end

end Goldbach.DS7.Finite
