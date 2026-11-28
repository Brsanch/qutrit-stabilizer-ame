import QeccFarkas.Core

/-!
# Farkas Certificate 22: `u4_rT2_aS0_w2`

- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `14d13609441adac446231686fdfa8e9a811f8d8fe6d180d6152463e90f0a89a4`)
- LP kind: `s0_hrx`, `n_vars = 64`, active eqs = `1/120`, active ubs = `1/258`
- Common denominator cleared: `D_act = 1`
- Kernel arithmetic ops: `130`
-/

namespace QeccFarkas.Cert22_u4_rT2_aS0_w2

/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/
def eqs : List (List Int × Int) := [
  -- orig eq row 13
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0)
]

/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/
def ubs : List (List Int × Int) := [
  -- orig ub row 0
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (-1))
]

/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/
def yEq : List Int := [1]

/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/
def yUb : List Int := [1]

/-- Kernel `decide` verification of the exact integer Farkas dual. -/
theorem cert_ok : checkFarkas eqs ubs yEq yUb = true := by
  decide

/-- Rational LP infeasibility for this case (no `q > 0`, `x ≥ 0` satisfies the system). -/
theorem infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ q * c.2) : False :=
  farkas_infeasible eqs ubs yEq yUb cert_ok q hq x hx heq hub

/-- Integer LP infeasibility corollary (`q = 1`). -/
theorem infeasible_int
    (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ c.2) : False :=
  farkas_infeasible_int eqs ubs yEq yUb cert_ok x hx heq hub

end QeccFarkas.Cert22_u4_rT2_aS0_w2
