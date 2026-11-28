import QeccFarkas.HRx
import QeccFarkas.Cert03_u2_rT7
import QeccFarkas.Cert04_u2_rT8
import QeccFarkas.Cert05_u2_rT6_aS0_w1
import QeccFarkas.Cert06_u2_rT6_aS0_w2
import QeccFarkas.Cert07_u2_rT6_aS0_w3
import QeccFarkas.Cert08_u2_rT6_aS0_w4
import QeccFarkas.Cert09_u2_rT6_aS0_w5

namespace QeccFarkas.HRxSoundU2
open QeccFarkas
open QeccFarkas.Krawtchouk
open QeccFarkas.HRx

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert03_eqs_sound : allMem (Cert03_u2_rT7.eqs.map (scaleConstraint 1)) (buildS0HRxLP sys2Lit 11 2 5 2 7 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert03_ubs_sound : allMem (Cert03_u2_rT7.ubs.map (scaleConstraint 1)) (buildS0HRxLP sys2Lit 11 2 5 2 7 none none false).2 = true := by decide
theorem hrx_03_u2_rT7_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 7 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 7 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert03_u2_rT7.infeasible cert03_eqs_sound cert03_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert04_eqs_sound : allMem (Cert04_u2_rT8.eqs.map (scaleConstraint 6144)) (buildS0HRxLP sys2Lit 11 2 5 2 8 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert04_ubs_sound : allMem (Cert04_u2_rT8.ubs.map (scaleConstraint 6144)) (buildS0HRxLP sys2Lit 11 2 5 2 8 none none false).2 = true := by decide
theorem hrx_04_u2_rT8_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 8 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 8 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert04_u2_rT8.infeasible cert04_eqs_sound cert04_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert05_eqs_sound : allMem (Cert05_u2_rT6_aS0_w1.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (1, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert05_ubs_sound : allMem (Cert05_u2_rT6_aS0_w1.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (1, 1)) none true).2 = true := by decide
theorem hrx_05_u2_rT6_aS0_w1_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (1, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (1, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert05_u2_rT6_aS0_w1.infeasible cert05_eqs_sound cert05_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert06_eqs_sound : allMem (Cert06_u2_rT6_aS0_w2.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (2, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert06_ubs_sound : allMem (Cert06_u2_rT6_aS0_w2.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (2, 1)) none true).2 = true := by decide
theorem hrx_06_u2_rT6_aS0_w2_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (2, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (2, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert06_u2_rT6_aS0_w2.infeasible cert06_eqs_sound cert06_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert07_eqs_sound : allMem (Cert07_u2_rT6_aS0_w3.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (3, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert07_ubs_sound : allMem (Cert07_u2_rT6_aS0_w3.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (3, 1)) none true).2 = true := by decide
theorem hrx_07_u2_rT6_aS0_w3_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (3, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (3, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert07_u2_rT6_aS0_w3.infeasible cert07_eqs_sound cert07_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert08_eqs_sound : allMem (Cert08_u2_rT6_aS0_w4.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (4, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert08_ubs_sound : allMem (Cert08_u2_rT6_aS0_w4.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (4, 1)) none true).2 = true := by decide
theorem hrx_08_u2_rT6_aS0_w4_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (4, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (4, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert08_u2_rT6_aS0_w4.infeasible cert08_eqs_sound cert08_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert09_eqs_sound : allMem (Cert09_u2_rT6_aS0_w5.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (5, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert09_ubs_sound : allMem (Cert09_u2_rT6_aS0_w5.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys2Lit 11 2 5 2 6 (some (5, 1)) none true).2 = true := by decide
theorem hrx_09_u2_rT6_aS0_w5_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (5, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 2) 11 2 5 2 6 (some (5, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u2 (by decide) Cert09_u2_rT6_aS0_w5.infeasible cert09_eqs_sound cert09_ubs_sound q hq x hx heq hub

end QeccFarkas.HRxSoundU2
