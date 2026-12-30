module

public import Assembly.Error
public import Pascal.Cuts.Three

/-!
# From three cut ranks to a uniform bound for the error

Only the three upper alphabets enter the additive term. Their sizes
are fixed before choosing the prime.
-/

@[expose] public section
open ArithmeticProofFramework Real Fintype
noncomputable section
namespace Singmaster.Arithmetic
open Site (a u l m r t stage W y)

theorem Stage.short_zero {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {s : Stage V} {X : V → Type} [∀ i, Fintype (X i)] {p k : ℕ} {x e : ℝ} :
    s.Short k (0 : Arr X (ZMod p)) x e := by
  intro j hj _
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  rw [show power j (0 : Arr X (ZMod p)) = 0 by ext; simp [power,zero_pow hj.ne']]
  exact upper_zero

namespace Screen
variable {σ I Λ Γ J L E H A N D B : Type} {p n : ℕ} [Fact p.Prime]
    (C : LiouvilleFlatCertificate) {G τ U : ℝ}
    [Fintype σ] [DecidableEq σ] [DecidableEq A] [DecidableEq N]
    [Fintype D] [Fintype E] [Fintype B] [DecidableEq B] [Nonempty B]
    [Nonempty D] [Nonempty E] [Fintype I] [Fintype Γ] [Fintype J]
    [Fintype L] [Fintype A] [Fintype N] [Fintype (TaggedCell σ I Λ J L E H)]
    (input : I → A) (output : I → N)
    (Q : (σ → N) → Matrix (B × E) (D × E) (ZMod p))
    (rd : H → Λ → Γ)
    (T : Rectangle.ErrorArray σ I I Γ J L E B D (ZMod p))

def additive (G τ U : ℝ) := 11 * W G τ + 6 * W G τ * U

theorem additive_nonneg (G τ : ℝ) (hu : 0 ≤ U) : 0 ≤ additive G τ U := by
  have := Site.W_pos G τ
  unfold additive
  positivity

theorem short_of_cuts {x : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ τ) (hu : 0 ≤ U)
    (hl : log (card ((σ → I) × L)) ≤ U)
    (hm : log (card (Cuts.Middle Γ J (σ → I))) ≤ U)
    (hr : log (card L) ≤ U)
    (hc : T ≠ 0 → ∃ b c d : ℕ, Cuts.ThreeCuts T b c d ∧
      0 < b ∧ 0 < c ∧ 0 < d ∧
      log b + G * log c + τ * log d + log (card B) +
        √(1+τ^2) * log (card (σ → A)) + √(G^2+τ^2) * log (card (σ → N)) ≤ x) :
    (stage C G τ).Short (2^n) (errorOut (Λ := Λ) input output Q rd T)
      x (additive G τ U * (1+n)) := by
  by_cases h : T = 0
  · have hz : errorOut (Λ := Λ) input output Q rd T = 0 := by
      funext z
      simp [errorOut,Rectangle.testError,h]
    rw [hz]
    exact Stage.short_zero
  obtain ⟨b,c,d,Hs,hb,hc,hd,hx⟩ := hc h
  obtain ⟨x₀,h⟩ := Function.ne_iff.mp h
  obtain ⟨m₀,h⟩ := Function.ne_iff.mp h
  have : Nonempty ((σ → I) × L) := ⟨x₀.1⟩
  have : Nonempty (Cuts.Middle Γ J (σ → I)) := ⟨m₀⟩
  have : Nonempty L := ⟨x₀.1.2⟩
  have h₃ := Hs.third_le.pull id (fun q : ((σ → I) × L) × Cuts.Middle Γ J (σ → I) × L =>
    (q.2.1.1,q.1,q.2.1.2,q.2.2))
  have hh : (stage C G τ).Short (2^n) (Stage.five u l m r t T)
      (log b + G*log c + τ*log d) (Stage.Frame.error (W G τ) U n) := by
    intro i hi hn
    have h' := (Site.frame C G τ).from_ranks (Z := T) hi hn hb hc hd
      Hs.first_le Hs.second_le h₃ (Site.stage_le C G τ) (Site.W_pos G τ) hl hm hr
    simp only [Site.frame,stage,Site.uz,Site.zv hG,Site.uw ht] at h'
    rw [show (2 * log b + 2 * G * log c + 2 * τ * log d) / 2 =
      log b + G*log c + τ*log d by ring] at h'
    exact h'
  apply (error_short input output Q rd T hh).mono _
    (Stage.Frame.error_linear (Site.W_pos _ _).le hu n)
  simpa only [Stage.leg,stage,Site.au,Site.al,Site.mt,one_mul] using hx

end Screen
end Singmaster.Arithmetic
