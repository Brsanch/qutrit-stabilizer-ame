import QeccFarkas.Core

/-!
# Farkas Certificate 01: `u_ge7_A1_to_A6_zero`

- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `14d13609441adac446231686fdfa8e9a811f8d8fe6d180d6152463e90f0a89a4`)
- LP kind: `slr_1d`, `n_vars = 12`, active eqs = `12/13`, active ubs = `1/19`
- Common denominator cleared: `D_act = 40310784`
- Kernel arithmetic ops: `169`
-/

namespace QeccFarkas.Cert01_u_ge7_A1_to_A6_zero

/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/
def eqs : List (List Int × Int) := [
  -- orig eq row 1
  ([40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784, 40310784], 793437161472),
  -- orig eq row 2
  ([0, 40310784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0),
  -- orig eq row 3
  ([0, 0, 40310784, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0),
  -- orig eq row 4
  ([0, 0, 0, 40310784, 0, 0, 0, 0, 0, 0, 0, 0], 0),
  -- orig eq row 5
  ([0, 0, 0, 0, 40310784, 0, 0, 0, 0, 0, 0, 0], 0),
  -- orig eq row 6
  ([0, 0, 0, 0, 0, 40310784, 0, 0, 0, 0, 0, 0], 0),
  -- orig eq row 7
  ([0, 0, 0, 0, 0, 0, 40310784, 0, 0, 0, 0, 0], 0),
  -- orig eq row 8
  ([(-40308736), 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048], 0),
  -- orig eq row 9
  ([180224, (-40148992), 143360, 124928, 106496, 88064, 69632, 51200, 32768, 14336, (-4096), (-22528)], 0),
  -- orig eq row 10
  ([7208960, 5734400, (-35885056), 3282944, 2306048, 1495040, 849920, 370688, 57344, (-90112), (-71680), 112640], 0),
  -- orig eq row 11
  ([173015040, 119930880, 78790656, 7790592, 26370048, 12103680, 3809280, (-6144), (-835584), (-172032), 491520, (-337920)], 0),
  -- orig eq row 12
  ([2768240640, 1635778560, 885522432, 421920768, 122548224, 39659520, (-2918400), (-6678528), 12288, 2224128, (-1536000), 675840], 0)
]

/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/
def ubs : List (List Int × Int) := [
  -- orig ub row 0
  ([(-2048), 1024, (-512), 256, (-128), 64, (-32), 16, (-8), 4, (-2), 1], 0)
]

/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/
def yEq : List Int := [(-4), 39366, 118098, 78732, 52488, 19683, 6561, (-669222), (-314928), (-118098), (-32805), (-6561)]

/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/
def yUb : List Int := [1088391168]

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

end QeccFarkas.Cert01_u_ge7_A1_to_A6_zero
