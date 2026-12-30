module

public import Pascal.MixedGrid.Transfer
public import Pascal.MixedGrid.Direction

/-!
# Recenter a common factor at a grid point

The available shifts form a small square inside the larger rectangular
grid. Moving a hypothetical common factor to a zero at the origin allows
the square common-factor theorem to be used on that smaller scale.
-/

@[expose] public section
namespace Singmaster.MixedGrid

open Singmaster.Affine (Poly separated misses)
open Grid (shiftBox translate shift atPoint lineThreshold windowPoint)

variable {K : Type*} [Field K] {p B M L n N x y d e : ℕ}

/-- One characteristic bound works at every grid point and every target. -/
def threshold (B M x y : ℕ) : ℕ :=
  max (lineThreshold (400*B) M (2*M) (y+M) (x+y+M))
    (2*(B*M)*(B*M)+2*(B*M)+2*(B*M))

theorem line_mono {B B' a a' b b' n n' N N' : ℕ}
    (hB : B ≤ B') (ha : a ≤ a') (hb : b ≤ b') (hn : n ≤ n') (hN : N ≤ N') :
    lineThreshold B a b n N ≤ lineThreshold B' a' b' n' N' := by
  unfold lineThreshold
  have h := Nat.mul_le_mul_left 50 hB
  exact max_le_max (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    (Nat.add_le_add (Nat.mul_le_mul h (Nat.add_le_add hn ha))
      (Nat.mul_le_mul h (Nat.add_le_add hN hb)))

variable [CharP K p] {f q : Poly K}

omit [CharP K p] in
theorem shift_dvd {z : ℕ × ℕ} (i j : ℕ) (hd : q ∣ translate z f) :
    shift (i:K) (j:K) q ∣ translate z (shift (i:K) (j:K) f) := by
  have hh := map_dvd (shift (i:K) (j:K)) hd
  unfold translate at hh ⊢
  rwa [Grid.shift_shift, add_comm _ (i:K), add_comm _ (j:K),
    ← Grid.shift_shift]

theorem recenter {i j : ℕ}
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * L) (hf₂ : f.degreeOf 1 ≤ B * L)
    (hB : 0 < B) (hlarge : 2500 * B ≤ L) (hL : L ≤ 2*M)
    (hp : lineThreshold B L L (n-i) (N-j) < p)
    (hn : i+L ≤ n) (hN : j+L ≤ N)
    (hfar : ¬ ∃ w, NearLine (200*B) M (n-i) (N-j) w)
    (hq : Irreducible q) (hd : ∀ z ∈ shiftBox L L, q ∣ translate z f)
    (hz : atPoint (i:K) (j:K) q = 0) :
    atPoint (n:K) (N:K) q ≠ 0 := by
  have hf' : shift (i:K) (j:K) f ≠ 0 :=
    (map_ne_zero_iff (Grid.shiftEquiv _ _) (Grid.shiftEquiv _ _).injective).mpr hf
  have hz' : atPoint (0:K) (0:K) (shift (i:K) (j:K) q) = 0 := by
    simpa only [Grid.atPoint_shift, zero_add] using hz
  have he := Grid.no_common_factor hf'
    (by simpa only [Grid.degreeOf_shift] using hf₁)
    (by simpa only [Grid.degreeOf_shift] using hf₂)
    hB le_rfl hlarge hL hp (by omega) (by omega) hfar
    (Grid.irreducible_shift hq (i:K) (j:K))
    (fun z h => shift_dvd i j (hd z h)) (show 0 < L by omega) (show 0 < L by omega)
    (by simpa only [Nat.cast_zero] using hz') (Nat.zero_le L) (Nat.zero_le L)
  simpa only [Nat.add_zero, Grid.atPoint_shift, ← Nat.cast_add,
    Nat.sub_add_cancel (show i ≤ n by omega), Nat.sub_add_cancel (show j ≤ N by omega)] using he

theorem separated_window (he : e ≤ d) (hM : M = d+3*e) (hB : 0 < B)
    (hlarge : 200000000*B ≤ d) (hxy : x ≤ y) (hcl : Clear (1600000*B) d x y)
    (hp : threshold B M x y < p) (hf : f ≠ 0)
    (hf₁ : f.degreeOf 0 ≤ B*M) (hf₂ : f.degreeOf 1 ≤ B*M) :
    separated M (2*M) Finset.univ (windowPoint K (y+d) (x+y+d+e) e e)
      (fun z : ↥(shiftBox (M/200) (M/200)) => translate z.val f) := by
  intro q hq hd hmiss z _
  unfold misses at hmiss
  push Not at hmiss
  obtain ⟨i,hi,j,hj,hz⟩ := hmiss
  let n := y+d+z.1.val
  let N := x+y+d+e+z.2.val
  have hu : z.1.val ≤ e := Nat.le_of_lt_succ z.1.isLt
  have hv : z.2.val ≤ e := Nat.le_of_lt_succ z.2.isLt
  have hx : 12*d < x :=
    (Nat.mul_le_mul_right d (by omega : 12 ≤ 1600000*B)).trans_lt hcl.1
  have hl : 2500*(400*B) ≤ M/200 := by omega
  have hm : B*M ≤ (400*B)*(M/200) := by
    rw [mul_comm 400 B, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp' : lineThreshold (400*B) (M/200) (M/200) (n-i) (N-j) < p := by
    apply lt_of_le_of_lt _ (max_lt_iff.mp hp).1
    exact line_mono le_rfl (by omega) (by omega) (by unfold n; omega) (by unfold N; omega)
  have hn : i+M/200 ≤ n := by unfold n; omega
  have hN : j+M/200 ≤ N := by unfold N; omega
  have hfar : ¬ ∃ w, NearLine (200*(400*B)) M (n-i) (N-j) w := by
    rw [show 1600000*B = 20*(200*(400*B)) by ring] at hcl
    exact hcl.shifted (by omega) (by unfold n; omega) (by unfold n; omega)
      (by unfold N; omega) (by unfold N; omega)
  exact recenter hf (hf₁.trans hm) (hf₂.trans hm) (by omega) hl (by omega)
    hp' hn hN hfar hq (fun z h => hd ⟨z,h⟩) hz

end Singmaster.MixedGrid
