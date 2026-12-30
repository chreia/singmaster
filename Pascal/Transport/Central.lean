module

public import Pascal.Transport.Route

/-!
# Matching the top box to its central translate
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module Mask Hermite

variable {α β : Type*} [Fintype α] [Fintype β] {D m ℓ v w p q A W L B a : ℕ} {y : ℤ}

def reorder (e : α ≃ β) (σ : Equiv.Perm β) : Equiv.Perm α :=
  (e.trans σ).trans e.symm

theorem mismatch_reorder (e : α ≃ β) (σ : Equiv.Perm β) (f g : β → Mask) :
    mismatch (reorder e σ) (f ∘ e) (g ∘ e) = mismatch σ f g := by
  rw [mismatch_sum, mismatch_sum, ← Equiv.sum_comp e
    (fun j => if f j ≠ g (σ j) then (1:ℕ) else 0)]
  simp [reorder]

def topOrder (h : m^4 ∣ D) : Fin D ≃ Fin (D/m^4) × Symbol m :=
  (boxOrder h).trans (Equiv.prodComm _ _)

def topMatch (h : m^4 ∣ D) (y : ℤ) : Equiv.Perm (Fin D) :=
  reorder (topOrder h) (fiberPerm (fun _ => (leftPerm m (central y)).symm))

def shifted (D m : ℕ) (y : ℤ) (i : Fin D) := central y * canonical D m i

theorem mismatch_top (h : m^4 ∣ D) (hy : y.natAbs ≤ m) :
    m * mismatch (topMatch h y) (canonical D m) (shifted D m y) ≤ 2 * D := by
  let f (i : Fin (D/m^4) × Symbol m) := i.2.val
  let g (i : Fin (D/m^4) × Symbol m) := central y * i.2.val
  have ha : canonical D m = f ∘ topOrder h := by funext i; simp [canonical,h,f,topOrder]
  have hb : shifted D m y = g ∘ topOrder h := by funext i; simp [shifted,canonical,h,g,topOrder]
  rw [ha,hb,topMatch,mismatch_reorder]
  have he := mismatch_fiberPerm_le (fun _ : Fin (D/m^4) => (leftPerm m (central y)).symm)
    f g (fun _ => mismatch_central m y)
  rw [Fintype.card_fin] at he
  calc
    _ ≤ m*(D/m^4*(2*m*m^2)) := by
      refine Nat.mul_le_mul_left _ (he.trans ?_)
      gcongr
    _ = 2*(m^4*(D/m^4)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' h]

def centerRate (m : ℕ) : ℚ := 2/(m:ℚ)

theorem positive_box (hp : 0 < D) (h : m^4 ∣ D) : 0 < m := by
  by_contra! h'
  have hm : m = 0 := by omega
  simp [hm] at h
  omega

theorem fraction_of_factor {r x f : ℕ} (hm : 0 < m) (h : m*x ≤ r*f) :
    (x : ℚ) ≤ ((r:ℚ)/m)*f := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast h

theorem top_fraction (hp : 0 < D) (h : m^4 ∣ D) (hy : y.natAbs ≤ m) :
    (mismatch (topMatch h y) (canonical D m) (shifted D m y) : ℚ) ≤
      centerRate m * Fintype.card (Fin D) := by
  simpa [centerRate] using fraction_of_factor (positive_box hp h) (mismatch_top h hy)

theorem estimate_top {K : Type*} [Field K] {U V : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
    (F : Mask → U →ₗ[K] V) (hp : 0 < D) (h : m^4 ∣ D) (hy : y.natAbs ≤ m) :
    Estimate F (canonical D m) (shifted D m y) (Layer.perm (topMatch h y)) 0 (centerRate m) :=
  Estimate.perm _ _ _ _ (top_fraction hp h hy)

private theorem central_error {z s t x r : ℕ} {c b : ℚ}
    (hx : (x:ℚ) ≤ c*s) (hr : (r:ℚ) ≤ b*z*t) :
    ((s*r + z*x*t : ℕ) : ℚ) ≤ (c+b)*((z*s:ℕ):ℚ)*t := by
  push_cast
  calc
    _ ≤ (s:ℚ)*(b*z*t) + z*(c*s)*t := by gcongr
    _ = _ := by ring

def repairTop (L q v w ℓ : ℕ) (h : m^4 ∣ D) (y : ℤ) (X Y : Fin D → Mask) :=
  repairEdge (lineAt L q v) w ℓ (topMatch h y) X Y

variable [Fact p.Prime]

theorem simulate_top (hp : 0 < D) (h : m^4 ∣ D) (hy : y.natAbs ≤ m)
    (hv : PacketScale L q A W p v) (hr : Room v (nodes L v) w ℓ a)
    (hB : 2+nodes L v+Word.repairRadius ℓ a ≤ 2^B) {X Y : Fin D → Mask}
    (hX : Replacement ℓ a X (canonical D m)) (hY : Replacement ℓ a Y (shifted D m y)) :
    Layer.Compatible ℓ
      (Layer.copies (bufferAt L q v w) (Layer.perm (topMatch h y)))
      (repairTop L q v w ℓ h y X Y) ∧
    Estimate (packetMap p L q A) (buffered (nodes L v) (q/v) w X)
      (buffered (nodes L v) (q/v) w Y) (repairTop L q v w ℓ h y X Y)
      (repairBits (nodes L v) (q/v) B) (centerRate m + repairRate (lossConst L W) v) := by
  have hh := Simulates.perm (Hermite.neutral ℓ (nodes L v) (q/v))
    (hv.cost (Word.repairRadius ℓ a)) w (topMatch h y)
    hX.small hY.small hX.congruent hY.congruent
  refine ⟨hh.compatible, Estimate.of_cost hh.cost (repair_bits hB _) ?_⟩
  rw [@Fintype.card_prod (bufferAt L q v w) (Fin D) _ _]
  exact central_error (top_fraction hp h hy) (repair_rate hr (lineError_mul p L q A W v))

end Singmaster.Transport
