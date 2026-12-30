module

public import Pascal.Cuts.Probe
public import Pascal.Cuts.Kernel
public import Pascal.Cuts.Power
public import Pascal.Cuts.Prices

/-!
# Endpoint dimensions for the packet error

The three dimensions are positive when the error tensor is nonzero.
The estimates apply to matrices over an arbitrary field. All logarithmic
budgets below are real numbers.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Real Fintype

variable {K Λ J L P R S X I Y V σ A N : Type*} [Field K]
  [Fintype Λ] [Fintype σ] [DecidableEq σ] [Fintype X] [Fintype I] [Fintype V]
  [Fintype A] [Fintype N] [Nonempty X] [Nonempty I] [Nonempty V]
  {T : Bank K Λ σ X Y I V A N} {O : Features K Λ J L P R S}
  {g h k r s t : ℕ} {B β lam kap c C a : ℝ}

/-- The two compressed ranks r,s need no positive lower bound. The
ordinary prices and the logarithmic cost of the center tags are allowed
to grow with the shape of the rectangle. -/
theorem error_prices (o : Slices O g h k) (D : T.Repair r s)
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (ht : β * card σ ≤ (t:ℝ) + 1) (hc : 2*c ≤ lam*β/2) (hk : 2*c + 200 ≤ kap*β/2)
    (h₃ : log 3 ≤ c*B) (h₂ : log 2 ≤ 2*B)
    (hr : (r:ℝ) ≤ ↑(card X * card I) * exp (-(lam*B)))
    (hs : (s:ℝ) ≤ ↑(card X * card I) * exp (-(kap*B)))
    (hg : (g:ℝ) ≤ exp a) (hh : (h:ℝ) ≤ exp a)
    (hl : (card Λ:ℝ) * k ≤ exp (a + 200*(card σ*B)))
    (hA : (card A:ℝ) ≤ exp (C*B)) (hN : (card N:ℝ) ≤ exp (C*B))
    (hne : rectangle O (T.error t) ≠ 0) :
    ∃ r₁ r₂ r₃ : ℕ, ThreeCuts (rectangle O (T.error t)) r₁ r₂ r₃ ∧
      0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
      log r₁ ≤ card σ * log ↑(card X * card I) + a - c*(card σ * B) ∧
      log r₂ ≤ card σ * log (card V) + a ∧
      log r₃ ≤ a + (C+202)*(card σ*B) := by
  have cut := error_cuts o D t
  obtain ⟨x,m,y,hz⟩ :
      ∃ x m y, rectangle O (T.error t) x m y ≠ 0 := by
    by_contra! hz
    exact hne (by funext x m y; exact hz _ _ _)
  obtain ⟨h₁',h₂',h₃'⟩ := cut.positive hz
  refine ⟨_,_,_,cut,h₁',h₂',h₃',?_,?_,?_⟩
  · exact first_price hB hlam hkap ht hc hk h₃ hr hs hg
      (by simpa only [Nat.cast_mul] using hl) (Nat.mul_pos card_pos card_pos) h₁'
  · exact second_price _ hh card_pos h₂'
  · exact third_price' h₂ hl hA hN h₃'

theorem degree_budget {θ : Type*} [Fintype θ] (d : θ → ℕ)
    (hd : (↑(∏ j, (1+4*d j)) : ℝ) ≤ exp a) :
    (↑(∏ j, (2*d j+1)) : ℝ) ≤ exp a := by
  apply le_trans _ hd
  exact Nat.cast_le.mpr (Finset.prod_le_prod fun j _ => by omega)

end Singmaster.Cuts

