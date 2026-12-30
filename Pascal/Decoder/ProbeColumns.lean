module

public import Pascal.Decoder.Linear

/-!
# Ordinary probes as polynomial columns

Both probe families arise by taking Taylor columns of polynomial row
families. The shared multiplier can therefore be inserted by the ordinary
product rule at any lower order.
-/

@[expose] public section

namespace Singmaster.Decoder

open MvPolynomial

variable {K X Y : Type} [Field K]
variable {m e J : ℕ} {r₁ r₂ : Products.Exp4 → Prop}

theorem shift_eq (z : Fin 4 → K) : Cuts.shift z = Products.shift z := by
  apply MvPolynomial.ringHom_ext
  · intro u
    rw [Cuts.shift_C, Products.shift_C]
  · intro i
    rw [Cuts.shift, eval₂Hom_X', Products.shift_X, add_comm]

/-- Row polynomials of the first probe. -/
noncomputable def lower (r₁ r₂ : Products.Exp4 → Prop) :
    RowIndex r₁ r₂ → MvPolynomial (Fin 4) K :=
  Sum.elim (fun s => monomial s.1 1) 0

/-- Row polynomials of the second probe. -/
noncomputable def upper (m e : ℕ) (r₁ r₂ : Products.Exp4 → Prop) :
    RowIndex r₁ r₂ → MvPolynomial (Fin 4) K :=
  Sum.elim 0 (fun s => Products.P m (MvPolynomial.X 0) ^ e * monomial s.1 1)

theorem column_lower (g : Products.Grid X Y K) (a : X × Y) (u : Products.Jet J) :
    Cuts.column (g.point a) (lower r₁ r₂) u.1 = g.S₁ J r₁ r₂ (a,u) := by
  funext i
  cases i <;>
    simp [Cuts.column, shift_eq, lower, Products.Grid.S₁, Products.Grid.columns]

theorem column_upper (g : Products.Grid X Y K) (a : X × Y) (u : Products.Jet J) :
    Cuts.column (g.point a) (upper m e r₁ r₂) u.1 = g.S₂ m e J r₁ r₂ (a,u) := by
  funext i
  cases i <;>
    simp [Cuts.column, shift_eq, upper, Products.Grid.S₂, Products.Grid.columns]

theorem column_difference (g : Products.Grid X Y K) (a : X × Y) (u : Products.Jet J) :
    Cuts.column (g.point a) (lower r₁ r₂ - upper m e r₁ r₂) u.1 =
      g.S₁ J r₁ r₂ (a,u) - g.S₂ m e J r₁ r₂ (a,u) := by
  rw [← column_lower, ← column_upper]
  funext i
  rw [Pi.sub_apply, Cuts.column, Pi.sub_apply, map_sub, coeff_sub]
  rfl

end Singmaster.Decoder
