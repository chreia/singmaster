module

public import Pascal.MixedPair.Prefix

/-!
# Row degree for the mixed product and its prefixes
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph Singmaster.Pair Slot MvPolynomial

variable {K : Type*} [CommRing K] {p M A B c d e : ℕ}

/-- Total degree in the two row bases measured in multiples of p. -/
def Row (p M d : ℕ) (f : Jet K) : Prop := Size p M M (d*(p*M)) 0 f

namespace Row

variable {f g : Jet K}

theorem xBase (p M : ℕ) : Row p M 1 ((X (.inl x) : Jet K)^p) :=
  ((Size.xBase p M M).power p).mono (by simp) (by simp)

theorem yBase (p M : ℕ) : Row p M 1 ((X (.inl y) : Jet K)^p) :=
  ((Size.yBase p M M).power p).mono (by simp) (by simp)

theorem shift (h : Row p M d f) (c : ℕ) : Row p M d (f-(c : Jet K)) := by
  have hc := (Size.const p M M (c : K)).mono (Nat.zero_le (d*(p*M))) le_rfl
  rw [map_natCast] at hc
  exact Size.minus h hc

theorem diff (h : Row p M d f) (h' : Row p M d g) : Row p M d (f-g) :=
  Size.minus h h'

theorem times (h : Row p M d f) (h' : Row p M e g) : Row p M (d+e) (f*g) := by
  unfold Row
  rw [add_mul]
  exact Size.times h h'

theorem product (h : Row p M 1 f) (j : ℕ) : Row p M j (Products.P j f) := by
  simpa [Row] using (Size.product j h)

theorem control (h : Row p M d f) {k : ℕ} (hd : d ≤ k*M) : Controlled p M M k 0 f :=
  Size.mono h ((Nat.mul_le_mul_right (p*M) hd).trans_eq (by ring)) le_rfl

theorem second (p M A B c : ℕ) : Row p M (A+B) (Collapse.rhs p A B c : Jet K) :=
  (((yBase p M).shift c).product A).times (((yBase p M).diff (xBase p M)).product B)

theorem second_power (p c i : ℕ) (hM : A+B = M) :
    Controlled p M M i 0 ((Collapse.rhs p A B c : Jet K)^i) := by
  simpa using ((second (K := K) p M A B c).control (k := 1) (by omega)).power i

theorem prefixY (p M A c j : ℕ) :
    Row p M j (segment A c j (X (.inl x)^p) (X (.inl y)^p) : Jet K) := by
  have h := (((yBase (K := K) p M).shift c).product (min j A)).times
    (((yBase p M).diff (xBase p M)).product (j-A))
  rwa [show min j A + (j-A) = j by omega] at h

theorem shortY (A c : ℕ) {k s : ℕ} (hk : k < M) (hs : s < p) :
    Controlled p M M 1 0
      ((X (.inl y) : Jet K)^s * segment A c k (X (.inl x)^p) (X (.inl y)^p)) := by
  have h := Size.times ((Size.yBase (K := K) p M M).power s) (prefixY p M A c k)
  refine h.mono ?_ (by simp)
  have hle : s+k*p ≤ M*p := by
    have hkp := Nat.mul_le_mul_right p (show k+1 ≤ M from hk)
    rw [Nat.succ_mul] at hkp
    omega
  exact (show s*M + k*(p*M) = (s+k*p)*M by ring).trans_le
    ((Nat.mul_le_mul_right _ hle).trans_eq (by ring))

theorem residual (A c : ℕ) {j r k s : ℕ} (hj : j < M) (hr : r < p)
    (hk : k < M) (hs : s < p) (t : K) :
    Controlled p M M 2 0
      (C t * ((X (.inl x))^r * Products.P j (X (.inl x)^p) *
        ((X (.inl y))^s * segment A c k (X (.inl x)^p) (X (.inl y)^p)))) := by
  have hX : Controlled p M M 1 0 (_ : Jet K) := Size.xPrefix hj hr M
  exact (hX.times (shortY A c hk hs)).scalar t

end Row

end Singmaster.MixedPair
