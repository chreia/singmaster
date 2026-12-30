module

public import Pascal.Transport.Errors

/-!
# Matching a partially translated box

Complete the injections on the points that stay in the box. For an
interpolation offset use a single completion for both ends of the move.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Finset

variable {m d e : ℕ} {g : Mask}

/-- The permutation agrees with the prescribed move on every point
with an image in the box. -/
theorem exists_match (m : ℕ) (f : Mask → Mask) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Symbol m), ∀ i : Symbol m, f i.val ∈ box m → (σ i).val = f i.val := by
  classical
  let A := {i : Symbol m // f i.val ∈ box m}
  let l : A → Symbol m := fun i => i.val
  let r : A → Symbol m := fun i => ⟨f i.val.val, i.property⟩
  have hr : Function.Injective r := by
    intro i j he
    exact Subtype.ext (Subtype.ext (hf (congrArg Subtype.val he)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair l r Subtype.val_injective hr
  exact ⟨σ, fun i hi => congrArg Subtype.val (hσ ⟨i,hi⟩)⟩

def leftPerm (m : ℕ) (g : Mask) : Equiv.Perm (Symbol m) :=
  (exists_match m (fun h => g*h) (fun _ _ he => mul_left_cancel he)).choose

def rightPerm (m : ℕ) (g : Mask) : Equiv.Perm (Symbol m) :=
  (exists_match m (fun h => h*g) (fun _ _ he => mul_right_cancel he)).choose

theorem leftPerm_apply {i : Symbol m} (h : g*i.val ∈ box m) :
    (leftPerm m g i).val = g*i.val :=
  (exists_match m (fun h => g*h) (fun _ _ he => mul_left_cancel he)).choose_spec i h

theorem rightPerm_apply {i : Symbol m} (h : i.val*g ∈ box m) :
    (rightPerm m g i).val = i.val*g :=
  (exists_match m (fun h => h*g) (fun _ _ he => mul_right_cancel he)).choose_spec i h

theorem mismatch_of_inner (σ : Equiv.Perm (Symbol m)) (A B : Symbol m → Mask)
    (h : ∀ i : Symbol m, i.val ∈ inner m d (e+d*m) → A i = B (σ i)) :
    mismatch σ A B ≤ edgeLoss m d e := by
  apply le_trans _ (card_edge _ _ _)
  apply card_le_card_of_injOn Subtype.val
  · intro i hi
    exact mem_sdiff.mpr ⟨i.property, fun h' => (mem_filter.mp hi).2 (h i h')⟩
  · exact Subtype.val_injective.injOn

theorem mismatch_left (m : ℕ) (hg : Fits d e g) :
    mismatch (leftPerm m g) (fun i => g*i.val) Subtype.val ≤ edgeLoss m d e :=
  mismatch_of_inner _ _ _ (fun _ hi => (leftPerm_apply (mul_mem_box hi hg).2).symm)

theorem mismatch_right (m : ℕ) (hg : Fits d e g) :
    mismatch (rightPerm m g) (fun i => i.val*g) Subtype.val ≤ edgeLoss m d e :=
  mismatch_of_inner _ _ _ (fun _ hi => (rightPerm_apply (mul_mem_box hi hg).1).symm)

/-- Offset permutation indexed by the prefix and the Hermite node only. -/
def offsetPerm (m : ℕ) (u : Mask) (b : Bool) (j : ℤ) : Equiv.Perm (Symbol m) :=
  rightPerm m (u * axis b j * u⁻¹)

theorem offsetPerm_apply {u : Mask} {b : Bool} {j : ℤ} {i : Symbol m}
    (h : i.val * (u * axis b j * u⁻¹) ∈ box m) (t : ℤ) :
    (offsetPerm m u b j i).val * u * axis b t = i.val * u * axis b (j+t) := by
  rw [offsetPerm, rightPerm_apply h, axis_add]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem mismatch_offset {u : Mask} (hu : Bounded e u) (b : Bool) {j : ℤ}
    (hj : j.natAbs ≤ d) (m : ℕ) (t : ℤ) :
    mismatch (offsetPerm m u b j)
      (fun i => i.val * u * axis b (j+t)) (fun i => i.val * u * axis b t) ≤
      edgeLoss m d (e*d) := by
  apply mismatch_of_inner
  intro i hi
  exact (offsetPerm_apply (mul_mem_box hi (hu.conj b hj)).1 t).symm

/-- Growing the box costs only the boundary fraction of the larger box. -/
def expandPerm (m M : ℕ) : Equiv.Perm (Symbol m × Symbol M) :=
  fiberPerm fun g => leftPerm M g.val

theorem mismatch_expand {M : ℕ} (h : m ≤ M) :
    mismatch (expandPerm m M) (fun i => i.1.val * i.2.val) (fun i => i.2.val) ≤
      m^4 * (8*m*M^3) := by
  rw [← card_symbol m]
  apply mismatch_fiberPerm_le
  intro g
  exact (mismatch_left M (bounded_of_mem_box g.property)).trans (edgeLoss_radius h)

/-- Inserting the small extra symbol at the buffer junction. -/
def bufferPerm (m M : ℕ) : Equiv.Perm (Symbol m × Symbol M) :=
  fiberPerm fun g => rightPerm M g.val

theorem mismatch_buffer {M : ℕ} (h : m ≤ M) :
    mismatch (bufferPerm m M) (fun i => i.2.val * i.1.val) (fun i => i.2.val) ≤
      m^4 * (8*m*M^3) := by
  rw [← card_symbol m]
  apply mismatch_fiberPerm_le
  intro g
  exact (mismatch_right M (bounded_of_mem_box g.property)).trans (edgeLoss_radius h)

/-- Matching a box to its central translate. -/
theorem mismatch_central (m : ℕ) (y : ℤ) :
    mismatch (leftPerm m (central y)).symm Subtype.val (fun i => central y * i.val) ≤
      2*y.natAbs*m^2 := by
  rw [mismatch_symm]
  have hc : Fits 0 y.natAbs (central y) := ⟨le_rfl,le_rfl,le_rfl⟩
  simpa only [edgeLoss, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] using mismatch_left m hc

end Singmaster.Transport
