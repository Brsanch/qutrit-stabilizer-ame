import QeccFarkas.Core

/-!
# Farkas Certificate 00: `u1_truncated_10_2_5_slr`

- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `14d13609441adac446231686fdfa8e9a811f8d8fe6d180d6152463e90f0a89a4`)
- LP kind: `slr_1d`, `n_vars = 11`, active eqs = `6/7`, active ubs = `1/17`
- Common denominator cleared: `D_act = 3359232`
- Kernel arithmetic ops: `84`
-/

namespace QeccFarkas.Cert00_u1_truncated_10_2_5_slr

/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/
def eqs : List (List Int × Int) := [
  -- orig eq row 0
  ([3359232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 3359232),
  -- orig eq row 2
  ([(-3358720), 512, 512, 512, 512, 512, 512, 512, 512, 512, 512], 0),
  -- orig eq row 3
  ([40960, (-3322880), 31744, 27136, 22528, 17920, 13312, 8704, 4096, (-512), (-5120)], 0),
  -- orig eq row 4
  ([1474560, 1142784, (-2506752), 603648, 396288, 230400, 105984, 23040, (-18432), (-18432), 23040], 0),
  -- orig eq row 5
  ([31457280, 20840448, 12877824, 3836928, 3422208, 1182720, 104448, (-185856), (-61440), 104448, (-61440)], 0),
  -- orig eq row 6
  ([440401920, 242221056, 118358016, 47910912, 9977856, 453120, (-1565184), (-182784), 494592, (-279552), 107520], 0)
]

/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/
def ubs : List (List Int × Int) := [
  -- orig ub row 1
  ([(-40960), 18176, (-7936), 3392, (-1408), 560, (-208), 68, (-16), (-1), 5], 0)
]

/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/
def yEq : List Int := [(-240), 570, 291, 109, 37, 7]

/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/
def yUb : List Int := [41472]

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

end QeccFarkas.Cert00_u1_truncated_10_2_5_slr
