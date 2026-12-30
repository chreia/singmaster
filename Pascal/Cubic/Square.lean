module

public import Pascal.Cubic.Cluster
public import Pascal.Fractions.Square

@[expose] public section

namespace Singmaster.Cubic

private theorem grow {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

theorem square (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤ 2^100000000 :=
  Fractions.square_of_cluster (K:=2^1024) cluster
    (grow (show 1024 ≤ 65536 by decide)) t

end Singmaster.Cubic

#print axioms Singmaster.Cubic.square



