module

public import Pascal.Products.Schedule

/-!
# Channel and packet sizes for the scheduled ordinary blocks

One aperture denominator works for every reduction prime. Choosing the
channel length coefficient one unit larger than the decoder cost leaves
room for the full packet.
-/

@[expose] public section

namespace Singmaster.Products

variable {H N P Q C D c R p A : ℕ}

namespace BlockSchedule

theorem packet_room (b : BlockSchedule H N P Q C D)
    (hc : C+1 ≤ c) (hR : 4*c*P ≤ R) (ha : A*R ≤ c*(H/N)*p) :
    4*A*P ≤ H/N*p ∧ A+C*(H/N)*p ≤ c*(H/N)*p := by
  have hp := b.order_pos
  have h₁ : 4*A*P ≤ H/N*p := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c)
    calc
      c*(4*A*P) = A*(4*c*P) := by ac_rfl
      _ ≤ A*R := Nat.mul_le_mul_left _ hR
      _ ≤ _ := ha.trans_eq (Nat.mul_assoc _ _ _)
  have h₂ : A ≤ H/N*p :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      ((Nat.le_mul_of_pos_right _ hp).trans h₁)
  refine ⟨h₁, (Nat.add_le_add_right h₂ _).trans ?_⟩
  apply le_trans _ (Nat.mul_le_mul_right p (Nat.mul_le_mul_right (H/N) hc))
  exact le_of_eq (by ring)

theorem packet_bounds (b : BlockSchedule H N P Q C D)
    (hc : C+1 ≤ c) (hR : 4*c*P ≤ R) (p : ℕ) :
    let A := c*(H/N)*p/R
    4*A*P ≤ H/N*p ∧ A + C*(H/N)*p ≤ c*(H/N)*p :=
  b.packet_room hc hR (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)

theorem packet_cap (b : BlockSchedule H N P Q C D)
    (hc : C+1 ≤ c) (hR : 4*c*P ≤ R) (p : ℕ) :
    let A := c*(H/N)*p/R
    4*A ≤ H/N/P*p ∧ A + C*(H/N)*p ≤ c*(H/N)*p :=
  ⟨b.jet_cap (b.packet_bounds hc hR p).1, (b.packet_bounds hc hR p).2⟩

end BlockSchedule

end Singmaster.Products
