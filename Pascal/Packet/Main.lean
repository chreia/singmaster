module

public import Pascal.Packet.Decode
public import Pascal.Packet.Line
public import Pascal.Packet.Inverse
public import Pascal.Packet.Path
public import Pascal.Packet.Ratios

/-!
# Two-slot packets

The translation and projection lemmas, Hermite sampling, dimension
estimates and central decoder use the same monomial indices. Absolute
error ranks remain valid after the final restriction. Normalizing by
the smaller dimension costs at most the same fixed dimension constant.
-/

@[expose] public section

namespace Singmaster.Packet

variable {p N A L W q : ℕ}

instance smallNonempty : Nonempty (Small p A) := ⟨⟨0, by simp⟩⟩
instance allowedNonempty : Nonempty (Allowed p N A) := ⟨⟨⟨0, by simp⟩, by simp⟩⟩

variable [Fact p.Prime]

theorem allowed_ratio (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) :
    Fintype.card (Allowed p N A) ≤ dimConst L W * Fintype.card (Small p A) :=
  allowed_count.trans (ambient_ratio hq hN hA)

theorem normalized_rank {z r E d : ℕ} (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A)
    (hr : z*r ≤ E*(d*Fintype.card (Allowed p N A))) :
    z*r ≤ E*dimConst L W*(d*Fintype.card (Small p A)) := by
  apply hr.trans
  apply (Nat.mul_le_mul_left E (Nat.mul_le_mul_left d (allowed_ratio hq hN hA))).trans
  exact le_of_eq (by ring)

end Singmaster.Packet

