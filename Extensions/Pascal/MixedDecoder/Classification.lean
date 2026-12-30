module

public import Pascal.MixedDecoder.Exclusion
public import Pascal.Numeric.Subpower
public import Pascal.Direction.Bounded

/-!
# Rigidity of two nearby representations

The exponent for the displacement is absolute. The same exponent handles
all interior ranges with an arbitrary fixed power bound on the row.
-/

@[expose] public section
namespace Singmaster.Directions

open FibFamily

def Adjacent (t N M n m : ℕ) : Prop :=
  N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
    M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i

def Short (A T : ℕ) : Prop :=
  ∀ ⦃t N M n m : ℕ⦄, T ≤ t → Left t N M → Left t n m → M < m →
    (N-n+(m-M))^A < m → Adjacent t N M n m

theorem short (hc : MixedDecoder.Bound) (hs : ThreeDirections) :
    ∃ A T : ℕ, 0 < A ∧ Short A T := by
  obtain ⟨R,A,hA,hex⟩ := hc
  obtain ⟨T,hT⟩ := bounded_left hs R
  refine ⟨A,T,hA,?_⟩
  intro t N M n m ht h₁ h₂ hm hg
  refine hT ht h₁ h₂ hm ?_
  have hn := Numeric.Carry.row_le h₁ h₂ hm
  have hm' := h₂.1.2.1
  have sh : Shift (N-n) (m-M) m (n-m) := by
    unfold Shift
    rw [Nat.add_sub_of_le hm'.le,Nat.add_sub_of_le hn,Nat.sub_sub_self hm.le]
    exact ⟨t,h₂,h₁⟩
  have hb : 0 < m-M := by omega
  by_contra! hR
  exact hg.not_ge (hex (sh.row_pos hb) hb sh hR.le)

theorem Short.variable {A T C t N M n m : ℕ} (s : Short A T) (hA : 0 < A)
    (hC : 0 < C) (ht : T ≤ t) (h₁ : Left t N M) (h₂ : Left t n m) (hm : M < m)
    (hu : Numeric.subpowerThreshold C A ≤ M) (hN : N ≤ M^C) :
    Adjacent t N M n m :=
  s ht h₁ h₂ hm ((Numeric.subpower hC hA h₁ h₂ hu hm hN).trans hm)

def InteriorRigidity : Prop :=
  ∀ C : ℕ, ∃ T : ℕ, ∀ ⦃t N M n m : ℕ⦄, T ≤ t → Left t N M → Left t n m →
    M < m → N ≤ M^C → Adjacent t N M n m

theorem rigidity (hc : MixedDecoder.Bound) (hs : ThreeDirections) : InteriorRigidity := by
  obtain ⟨A,T,hA,s⟩ := short hc hs
  intro C
  let X := Numeric.subpowerThreshold (C+1) A
  refine ⟨max T (2^(X^(C+1))),?_⟩
  intro t N M n m ht h₁ h₂ hm hN
  obtain ⟨hT,hX⟩ := max_le_iff.mp ht
  have hpos := h₁.1.1
  have hN' : N ≤ M^(C+1) := hN.trans (Nat.pow_le_pow_right hpos (Nat.le_succ _))
  refine s.variable hA (Nat.succ_pos C) hT h₁ h₂ hm ?_ hN'
  by_contra! hsmall
  have hrow : N ≤ X^(C+1) := hN'.trans (Nat.pow_le_pow_left hsmall.le _)
  have hlt : N.choose M < 2^N := Nat.choose_lt_two_pow _ _ (hpos.trans h₁.1.2.1)
  rw [h₁.1.2.2] at hlt
  exact hlt.not_ge ((Nat.pow_le_pow_right (by decide) hrow).trans hX)

end Singmaster.Directions
