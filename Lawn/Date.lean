/-!
# Calendar dates

Dates for statutory deadlines ("no later than 21 calendar days after…").
Kept to plain `Nat` arithmetic so the kernel can evaluate it.
-/

namespace Lawn

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Date

/-- Days since a fixed epoch, using Hinnant's `days_from_civil`, shifted to stay
in `Nat`. Valid for any year ≥ 1. -/
def toDays (d : Date) : Nat :=
  let y := if d.month ≤ 2 then d.year - 1 else d.year
  let era := y / 400
  let yoe := y - era * 400
  let mp := (d.month + 9) % 12
  let doy := (153 * mp + 2) / 5 + d.day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- Calendar days from `a` to `b`; `0` if `b` is not after `a`. -/
def daysBetween (a b : Date) : Nat := b.toDays - a.toDays

def le (a b : Date) : Bool := a.toDays ≤ b.toDays
def lt (a b : Date) : Bool := a.toDays < b.toDays

instance : ToString Date where
  toString d :=
    let pad (n : Nat) := if n < 10 then s!"0{n}" else toString n
    s!"{d.year}-{pad d.month}-{pad d.day}"

end Date

/-- Dollars and cents as a whole number of cents. -/
abbrev Cents := Nat

/-- Format cents as dollars, e.g. `$1234.50`. -/
def dollars (c : Cents) : String :=
  let cents := c % 100
  s!"${c / 100}.{if cents < 10 then "0" else ""}{cents}"

end Lawn
