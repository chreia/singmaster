module

public import Pascal.Transport.Middle

/-!
# Inserting and removing the small box at the buffer junction
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module Mask Hermite

variable {α β γ δ : Type*} [Fintype α] [Fintype γ]
  {D m w j r : ℕ}

theorem mismatch_order (e : α ≃ γ) (f : β ≃ δ) (σ : γ ≃ δ)
    (A : γ → Mask) (B : δ → Mask) :
    mismatch ((e.trans σ).trans f.symm) (A ∘ e) (B ∘ f) = mismatch σ A B := by
  rw [mismatch_sum, mismatch_sum, ← Equiv.sum_comp e
    (fun i => if A i ≠ B (σ i) then (1:ℕ) else 0)]
  simp

abbrev Joint (j r w D : ℕ) := Alphabet j r w × Fin D

def bufferOrder (j r w D : ℕ) : Joint j r w D ≃ (Node j r × Fin D) × Symbol w where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def outerOrder (j r : ℕ) (h : w^4 ∣ D) :
    Joint j r w D ≃ (Node j r × Fin D) × Symbol w where
  toFun i := ((i.1.1,(boxOrder h).symm (i.1.2,(boxOrder h i.2).2)),(boxOrder h i.2).1)
  invFun i := ((i.1.1,(boxOrder h i.1.2).1),(boxOrder h).symm (i.2,(boxOrder h i.1.2).2))
  left_inv i := by simp
  right_inv i := by simp

def ordinary (j r w D m : ℕ) (x : Joint j r w D) := canonical D m x.2

def joined (j r w D m : ℕ) := buffered j r w (canonical D m)

def unlink (j r m : ℕ) (h : w^4 ∣ D) : Equiv.Perm (Joint j r w D) :=
  ((bufferOrder j r w D).trans
    (fiberPerm fun i => rightPerm w (canonical D m i.2))).trans (outerOrder j r h).symm

theorem mismatch_unlink (j r : ℕ) (h : w^4 ∣ D) (hm : m ≤ w) :
    w * mismatch (unlink j r m h) (joined j r w D m) (ordinary j r w D w)
      ≤ 8*m * Fintype.card (Joint j r w D) := by
  let f (i : (Node j r × Fin D) × Symbol w) := i.2.val * canonical D m i.1.2
  let g (i : (Node j r × Fin D) × Symbol w) := i.2.val
  have ha : joined j r w D m = f ∘ bufferOrder j r w D := rfl
  have hb : ordinary j r w D w = g ∘ outerOrder j r h := by
    funext i
    simp [ordinary, canonical, h, g, outerOrder]
  rw [ha,hb,unlink,mismatch_order,Fintype.card_congr (bufferOrder j r w D),
    Fintype.card_prod,card_symbol]
  have he := mismatch_fiberPerm_le (fun i : Node j r × Fin D =>
      rightPerm w (canonical D m i.2)) f g
    (fun i => (mismatch_right w (canonical_bounded D m i.2)).trans (edgeLoss_radius hm))
  exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

def attachRate (m w : ℕ) : ℚ := ((8*m : ℕ) : ℚ)/w

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  (F : Mask → U →ₗ[K] V)

theorem estimate_unlink (j r : ℕ) (hp : 0 < D) (h : w^4 ∣ D) (hm : m ≤ w)
    (c : Mask) :
    Estimate F (fun i => c * joined j r w D m i) (fun i => c * ordinary j r w D w i)
      (Layer.perm (unlink j r m h)) 0 (attachRate m w) := by
  apply Estimate.perm
  rw [mismatch_mul_left]
  exact fraction_of_factor (positive_box hp h) (mismatch_unlink j r h hm)

theorem buffered_shifted (j r w D m : ℕ) (y : ℤ) :
    buffered j r w (shifted D m y) = fun i => central y * joined j r w D m i := by
  funext i
  unfold buffered shifted joined
  rw [← mul_assoc, ← central_comm, mul_assoc]
  rfl

end Singmaster.Transport
