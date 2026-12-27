import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Original Ferrers definitions for arXiv:2612.35794v1, Conjecture 6.1. -/
namespace P10
open Finset
abbrev Y := YoungDiagram
abbrev Cell := ℕ × ℕ
/-- The two entries are distinguished by the tags false and true. -/
abbrev Duo := Bool → YoungDiagram

/-- Distinct positive row lengths. Mathlib's rowLens omits all empty rows. -/
noncomputable def d (X : Y) := X.rowLens.toFinset.card

def mass (x : Duo) := (x false).cells.card + (x true).cells.card
noncomputable def rank (x : Duo) := d (x false) + d (x true)
def rho (q : ℕ) := Nat.sqrt (4 * q + 1) - 1
def valid (q : ℕ) (x : Duo) : Prop := mass x = q ∧ rank x = rho q
abbrev V (q : ℕ) := {x : Duo // valid q x}

/-- The two directed set differences are disjoint. -/
def dist (X Y : YoungDiagram) : ℕ := (X.cells \ Y.cells).card + (Y.cells \ X.cells).card
def adj (x y : Duo) : Prop := dist (x false) (y false) + dist (x true) (y true) = 2

/-- A graph isomorphism preserves and reflects the original distance-two relation. -/
def Iso (q r : ℕ) : Prop :=
  ∃ f : V q ≃ V r, ∀ x y : V q, adj x.val y.val ↔ adj (f x).val (f y).val

abbrev Arcs (q : ℕ) := {p : V q × V q // adj p.1.val p.2.val}
/-- Each undirected edge has two ordered orientations. -/
noncomputable def edges (q : ℕ) := Nat.card (Arcs q) / 2

/-- Both differences are written additively, with no truncated subtraction. -/
def Conjecture61 : Prop :=
  (∀ h k l : ℕ, h + 2 ≤ k → h + 2 ≤ l → Iso (k^2 + h) (l^2 + h)) ∧
  (∀ h k l : ℕ, h + 1 ≤ k → h + 1 ≤ l → Iso (k * (k+1) + h) (l * (l+1) + h)) ∧
  (∀ h : ℕ, edges ((h+1)^2 + h) = edges ((h+2)^2 + h) + (2*h^2 + h + 1)) ∧
  (∀ h : ℕ, 1 ≤ h →
    edges (h * (h+1) + h) = edges ((h+1) * (h+2) + h) + (4*h^2 + 2 - 2*h))

end P10
