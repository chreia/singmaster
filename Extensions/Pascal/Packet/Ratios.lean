module

public import Pascal.Packet.Indices

/-!
# Uniform dimension constants

For N ≤ Lqp and qp ≤ WA the same constant controls the ratio of
ambient to decoded dimension, and the aperture loss times q per
positive-slot level.
-/

@[expose] public section

namespace Singmaster.Packet

variable {p N A A' L W q : ℕ} [Fact p.Prime]

def dimConst (L W : ℕ) := (6*W*(L+1))^6

private theorem factors (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) :
    N+1 ≤ 6*W*(L+1)*(A/6+1) ∧
    N/p+1 ≤ 6*W*(L+1)*(A/6/p+1) ∧ q ≤ 6*W*(L+1)*(A/6/p+1) := by
  have hp := (Fact.out : p.Prime).pos
  have hb : N+1 ≤ 6*W*(L+1)*(A/6+1) := by
    calc
      N+1 ≤ L*q*p + q*p := Nat.add_le_add hN (Nat.mul_pos hq hp)
      _ = (L+1)*(q*p) := by ring
      _ ≤ (L+1)*(W*A) := Nat.mul_le_mul_left _ hA
      _ ≤ (L+1)*(W*(6*(A/6+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (by decide)).le)
      _ = 6*W*(L+1)*(A/6+1) := by ring
  have hq' : q ≤ 6*W*(A/6/p+1) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    have ht := (Nat.lt_mul_div_succ A (Nat.mul_pos (show 0 < 6 by decide) hp)).le
    rw [← Nat.div_div_eq_div_mul] at ht
    exact hA.trans ((Nat.mul_le_mul_left W ht).trans_eq (by ring))
  have ht : (L+1)*q ≤ 6*W*(L+1)*(A/6/p+1) :=
    (Nat.mul_le_mul_left (L+1) hq').trans_eq (by ring)
  refine ⟨hb, ?_, ?_⟩
  · have hd := Nat.div_le_div_right (c := p) hN
    rw [Nat.mul_div_cancel _ hp] at hd
    exact (show N/p+1 ≤ (L+1)*q by rw [Nat.succ_mul]; omega).trans ht
  · exact (show q ≤ (L+1)*q by rw [Nat.succ_mul]; omega).trans ht

theorem ambient_ratio (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) :
    Fintype.card (Ambient p N) ≤ dimConst L W * Fintype.card (Small p A) := by
  obtain ⟨hb,ht,_⟩ := factors hq hN hA
  apply ambient_count.trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hb 3) (Nat.pow_le_pow_left ht 3)).trans
  apply le_trans _ (Nat.mul_le_mul_left (dimConst L W) small_lower)
  unfold dimConst
  exact le_of_eq (by ring)

theorem loss_ratio (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) :
    q * (Fintype.card (Allowed p N A) - Fintype.card (Allowed p N A')) ≤
      dimConst L W * (A/p-A'/p+1) * Fintype.card (Small p A) := by
  obtain ⟨hb,ht,hu⟩ := factors hq hN hA
  apply (Nat.mul_le_mul_left q loss_count).trans
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul_right (A/p-A'/p+1)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hb 3) (Nat.pow_le_pow_left ht 2)))).trans
  apply le_trans _ (Nat.mul_le_mul_left _ small_lower)
  unfold dimConst
  exact le_of_eq (by ring)

theorem loss_ratio_packet {r r' : ℕ} (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q ≤ W*r) :
    q * (Fintype.card (Allowed p N (r*p)) - Fintype.card (Allowed p N (r'*p))) ≤
      dimConst L W * (r-r'+1) * Fintype.card (Small p (r*p)) := by
  have ha : q*p ≤ W*(r*p) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right p hA
  have ht := loss_ratio (A' := r'*p) hq hN ha
  rwa [Nat.mul_div_cancel _ (Fact.out : p.Prime).pos,
    Nat.mul_div_cancel _ (Fact.out : p.Prime).pos] at ht

end Singmaster.Packet

