module

public import Pascal.Fractions.Bands

/-!
# An explicit reduction to eight points in a square-root window
-/

@[expose] public section

namespace Singmaster.Fractions

private theorem next {k e : ℕ} (h : k ≤ 2^e) : k+1 ≤ 2^(e+1) := by
  rw [pow_succ]
  have h' : 0 < (2:ℕ)^e := by positivity
  omega

private theorem combine {x y e f : ℕ} (h : x ≤ 2^e) (h' : y ≤ 2^f) :
    x*y ≤ 2^(e+f) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm

private theorem grow {x a b : ℕ} (h : x ≤ 2^a) (h' : a ≤ b) : x ≤ 2^b :=
  h.trans (Nat.pow_le_pow_right (by decide) h')

theorem square_of_cluster {K : ℕ} (h : Cluster K) (hk : K ≤ 2^65536) (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤ 2^100000000 := by
  have h₁ := combine (show 7 ≤ (2:ℕ)^3 by decide) (next hk)
  have h₂ := next (combine (combine (le_refl ((2:ℕ)^8192)) (le_refl (2^100000)))
    (le_refl (2^8192)))
  have h₃ := combine (show 1024*129+1 ≤ (2:ℕ)^18 by decide) (combine h₁ h₂)
  exact grow ((square_count h le_rfl t).trans h₃) (by decide)

end Singmaster.Fractions

#print axioms Singmaster.Fractions.square_of_cluster
