module

public import Pascal.Transport.Word
public import Pascal.Transport.Matching

/-!
# Repairing congruent endpoints

Using a commutator with parameters ℓ and z/ℓ gives a horizontal word
whose six moves are all divisible by ℓ. Every edge uses the same number
and directions of moves, including unmatched edges.
-/

@[expose] public section

namespace Singmaster.Transport

open Mask Finset

instance (q : ℕ) (u v : Mask) : Decidable (Congruent q u v) := by
  unfold Congruent
  infer_instance

namespace Word

variable {ℓ m : ℕ} {u v : Mask}

/-- Radius bound for every parameter in a repair with endpoints of radius m. -/
def repairRadius (ℓ m : ℕ) := ℓ + 3*m + (3*m)*(3*m)

def repair (ℓ : ℕ) (u v : Mask) : Word :=
  let w := u⁻¹ * v
  [(true,w.y), (false,w.x)] ++ block ℓ (w.z / ℓ)

@[simp] theorem repair_length (ℓ : ℕ) (u v : Mask) : (repair ℓ u v).length = 6 := rfl

theorem run_repair (h : Congruent (ℓ^2) u v) : u * run (repair ℓ u v) = v := by
  have hz : (ℓ : ℤ) ∣ (u⁻¹*v).z :=
    dvd_trans (by rw [Nat.cast_pow, pow_two]; exact dvd_mul_right _ _) h.divisible.2.2
  unfold repair
  rw [run_append, run_block, Int.mul_ediv_cancel' hz]
  simp only [run_cons, run_nil, mul_one, ordered, mul_inv_cancel_left]

theorem repair_controlled (hu : Bounded m u) (hv : Bounded m v)
    (h : Congruent (ℓ^2) u v) :
    Controlled ℓ (repairRadius ℓ m) (repair ℓ u v) := by
  have hb : Bounded (3*m) (u⁻¹*v) := (hu.inv.mul hv).mono (by omega)
  have hd : (ℓ : ℤ) ∣ (↑(ℓ^2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, pow_two]
    exact dvd_mul_right _ _
  obtain ⟨hx,hy,hz⟩ := h.divisible
  have ht : (ℓ : ℤ) ∣ (u⁻¹*v).z / ℓ := Int.dvd_ediv_of_mul_dvd
    (by simpa only [Nat.cast_mul, pow_two] using hz)
  have ha : 3*m ≤ repairRadius ℓ m := by unfold repairRadius; omega
  unfold repair
  rw [controlled_append, controlled_cons, controlled_cons]
  refine ⟨⟨⟨hb.2.1.trans ha, hd.trans hy⟩, ⟨hb.1.trans ha, hd.trans hx⟩, controlled_nil⟩,
    controlled_block ?_ ?_ dvd_rfl ht⟩
  · rw [Int.natAbs_natCast]
    unfold repairRadius
    omega
  · exact (Int.natAbs_ediv_le_natAbs _ _).trans
      (hb.2.2.trans (Nat.le_add_left _ _))

/-- When congruence fails, keep the original endpoint of the edge. -/
def patched (ℓ : ℕ) (u v : Mask) : Word :=
  repair ℓ u (if Congruent (ℓ^2) u v then v else u)

@[simp] theorem patched_length (ℓ : ℕ) (u v : Mask) : (patched ℓ u v).length = 6 := rfl

theorem patched_controlled (ℓ : ℕ) (hu : Bounded m u) (hv : Bounded m v) :
    Controlled ℓ (repairRadius ℓ m) (patched ℓ u v) := by
  unfold patched
  split
  · exact repair_controlled hu hv (by assumption)
  · exact repair_controlled hu hu (.refl _ _)

theorem run_patched (ℓ : ℕ) (u v : Mask) :
    u * run (patched ℓ u v) = if Congruent (ℓ^2) u v then v else u := by
  unfold patched
  apply run_repair
  split
  · assumption
  · exact .refl _ _

theorem patched_prefix (ℓ : ℕ) (hu : Bounded m u) (hv : Bounded m v) (i : ℕ) :
    Bounded (m + 6 * repairRadius ℓ m) (u * run ((patched ℓ u v).take i)) :=
  hu.mul ((patched_controlled ℓ hu hv).prefix (by rw [patched_length]) i)

end Word

variable {α β : Type*} [Fintype α] {ℓ : ℕ} {A A' : α → Mask} {B B' : β → Mask}

/-- Repair all originally matched edges without charging their mismatches again. -/
theorem mismatch_patched (σ : α ≃ β)
    (ha : ∀ i, Congruent (ℓ^2) (A' i) (A i)) (hb : ∀ i, Congruent (ℓ^2) (B' i) (B i)) :
    mismatch σ (fun i => A' i * Word.run (Word.patched ℓ (A' i) (B' (σ i)))) B' ≤
      mismatch σ A B := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, fun he => hne ?_⟩
  have hc : Congruent (ℓ^2) (A' i) (B' (σ i)) :=
    (ha i).trans (by rw [he]; exact (hb _).symm)
  exact (Word.run_patched _ _ _).trans (ite_eq_left hc)

end Singmaster.Transport
