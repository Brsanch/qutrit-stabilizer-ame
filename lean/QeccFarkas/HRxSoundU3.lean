import QeccFarkas.HRx
import QeccFarkas.Cert10_u3_rT5
import QeccFarkas.Cert11_u3_rT6
import QeccFarkas.Cert12_u3_rT7
import QeccFarkas.Cert13_u3_rT4_aS0_w1
import QeccFarkas.Cert14_u3_rT4_aS0_w2
import QeccFarkas.Cert15_u3_rT4_aS0_w3_ge2
import QeccFarkas.Cert16_u3_rT4_aS0_w4_ge2

namespace QeccFarkas.HRxSoundU3
open QeccFarkas
open QeccFarkas.Krawtchouk
open QeccFarkas.HRx

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert10_eqs_sound : allMem (Cert10_u3_rT5.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 5 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert10_ubs_sound : allMem (Cert10_u3_rT5.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 5 none none false).2 = true := by decide
theorem hrx_10_u3_rT5_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 5 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 5 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert10_u3_rT5.infeasible cert10_eqs_sound cert10_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert11_eqs_sound : allMem (Cert11_u3_rT6.eqs.map (scaleConstraint 2)) (buildS0HRxLP sys3Lit 11 2 5 3 6 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert11_ubs_sound : allMem (Cert11_u3_rT6.ubs.map (scaleConstraint 2)) (buildS0HRxLP sys3Lit 11 2 5 3 6 none none false).2 = true := by decide
theorem hrx_11_u3_rT6_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 6 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 6 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert11_u3_rT6.infeasible cert11_eqs_sound cert11_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert12_eqs_sound : allMem (Cert12_u3_rT7.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 7 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert12_ubs_sound : allMem (Cert12_u3_rT7.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 7 none none false).2 = true := by decide
theorem hrx_12_u3_rT7_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 7 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 7 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert12_u3_rT7.infeasible cert12_eqs_sound cert12_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert13_eqs_sound : allMem (Cert13_u3_rT4_aS0_w1.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (1, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert13_ubs_sound : allMem (Cert13_u3_rT4_aS0_w1.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (1, 1)) none true).2 = true := by decide
theorem hrx_13_u3_rT4_aS0_w1_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (1, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (1, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert13_u3_rT4_aS0_w1.infeasible cert13_eqs_sound cert13_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert14_eqs_sound : allMem (Cert14_u3_rT4_aS0_w2.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (2, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert14_ubs_sound : allMem (Cert14_u3_rT4_aS0_w2.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (2, 1)) none true).2 = true := by decide
theorem hrx_14_u3_rT4_aS0_w2_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (2, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (2, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert14_u3_rT4_aS0_w2.infeasible cert14_eqs_sound cert14_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert15_eqs_sound : allMem (Cert15_u3_rT4_aS0_w3_ge2.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (3, 2)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert15_ubs_sound : allMem (Cert15_u3_rT4_aS0_w3_ge2.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (3, 2)) none true).2 = true := by decide
theorem hrx_15_u3_rT4_aS0_w3_ge2_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (3, 2)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (3, 2)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert15_u3_rT4_aS0_w3_ge2.infeasible cert15_eqs_sound cert15_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert16_eqs_sound : allMem (Cert16_u3_rT4_aS0_w4_ge2.eqs.map (scaleConstraint 1)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (4, 2)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert16_ubs_sound : allMem (Cert16_u3_rT4_aS0_w4_ge2.ubs.map (scaleConstraint 1)) (buildS0HRxLP sys3Lit 11 2 5 3 4 (some (4, 2)) none true).2 = true := by decide
theorem hrx_16_u3_rT4_aS0_w4_ge2_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (4, 2)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 3) 11 2 5 3 4 (some (4, 2)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u3 (by decide) Cert16_u3_rT4_aS0_w4_ge2.infeasible cert16_eqs_sound cert16_ubs_sound q hq x hx heq hub

end QeccFarkas.HRxSoundU3
