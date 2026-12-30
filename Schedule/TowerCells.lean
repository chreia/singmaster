module

public import Schedule.TowerRoot

/-!
# Short ranges of rows and columns
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

variable {S : Finset Position} {t D M N K R Y n m : ℕ} {x y : Position}

theorem length (hk : 0 < K) (hm : K ≤ M) :
    0 < M/K ∧ K*(M/K) ≤ M ∧ M ≤ 2*K*(M/K) := by
  have h := (Nat.le_div_iff_mul_le hk).mpr ((Nat.one_mul K).le.trans hm)
  refine ⟨h,Nat.mul_div_le M K,?_⟩
  apply (Nat.lt_mul_div_succ M hk).le.trans
  exact (Nat.mul_le_mul_left K (show M/K+1 ≤ 2*(M/K) by omega)).trans_eq (by ring)

theorem quotient (hm : 0 < M) (hn : 1073741824*M ≤ N) (hn' : N ≤ 2^K) :
    ∃ R : ℕ, 0 < R ∧ R ≤ 2^K ∧ 32768*M*R ≤ N ∧ N ≤ 65536*M*R := by
  let c := 32768*M
  let r := N/c
  have hc : 0 < c := Nat.mul_pos (by decide) hm
  have hr : 0 < r := (Nat.le_div_iff_mul_le hc).mpr (by unfold c; omega)
  refine ⟨r,hr,(Nat.div_le_self _ _).trans hn',Nat.mul_div_le N c,?_⟩
  calc
    _ ≤ c*(r+1) := (Nat.lt_mul_div_succ N hc).le
    _ ≤ c*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold c; ring

theorem estimate (hk : 0 < K) (hm : 0 < M) (hn : 1073741824*M ≤ N)
    (h₁ : K*D ≤ M) (h₂ : M ≤ 2*K*D)
    (hn' : N ≤ 65536*M*R) (hy : (1073741824*K)*Y ≤ N) :
    4096*(Y+D) ≤ R*D := by
  have hkd : (1073741824*K)*D ≤ N := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h₁).trans hn
  have hw : (1073741824*K)*(Y+D) ≤ 2*N := by rw [Nat.mul_add]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 262144*K*M from
    Nat.mul_pos (Nat.mul_pos (by decide) hk) hm)
  calc
    262144*K*M*(4096*(Y+D)) = (1073741824*K)*(Y+D)*M := by ring
    _ ≤ 2*N*(2*K*D) := Nat.mul_le_mul hw h₂
    _ ≤ 2*(65536*M*R)*(2*K*D) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn')
    _ = _ := by ring

theorem separated (hx : Left t x.1 x.2) (hy : Left t y.1 y.2)
    (hm : 4 ≤ y.2) (hd : 2*D ≤ y.2) (hn : y.2^2 < y.1) (hxy : x.2 < y.2) :
    D ≤ span x y := by
  have h := row_gap_square hx hy hxy hm hn hd
  unfold span
  omega

structure Cell (S : Finset Position) (t K M N : ℕ) : Prop where
  member : S.Nonempty
  scale : 1073741824 ≤ K
  wide : K ≤ M
  large : 1073741824*M ≤ N
  limit : N ≤ 2^K
  left : ∀ x ∈ S, Left t x.1 x.2
  sparse : ∀ x ∈ S, x.2^2 < x.1
  low : ∀ x ∈ S, M ≤ x.2
  high : ∀ x ∈ S, K*x.2 ≤ K*M+M
  row : ∀ x ∈ S, N ≤ x.1
  close : ∀ x ∈ S, (1073741824*K)*x.1 ≤ (1073741824*K)*N+N
  small : ∀ x ∈ S, x.1 ≤ 2^K

namespace Cell

variable (c : Cell S t K M N)
include c

theorem kpos : 0 < K := Nat.lt_of_lt_of_le (by decide) c.scale

theorem mpos : 0 < M := c.kpos.trans_le c.wide

theorem pos : 0 < t := by
  obtain ⟨x,hx⟩ := c.member
  exact (c.left x hx).1.2.2 ▸ Nat.choose_pos (c.left x hx).1.2.1.le

theorem twice (hx : x ∈ S) : x.2 ≤ 2*M := by
  apply Nat.le_of_mul_le_mul_left _ c.kpos
  rw [Nat.two_mul, Nat.mul_add]
  exact (c.high x hx).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ c.kpos) _)

theorem close_span (hx : x ∈ S) (hy : y ∈ S) : 1073741824*K*span x y ≤ N := by
  have hx' := c.close x hx
  have hy' := c.close y hy
  have hx₁ := Nat.mul_le_mul_left (1073741824*K) (c.row x hx)
  have hy₁ := Nat.mul_le_mul_left (1073741824*K) (c.row y hy)
  rw [span, Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  omega

theorem far (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hd : 2*D ≤ M) :
    D ≤ span x y := by
  have h₀ : 4 ≤ M := Nat.le_trans (Nat.le_trans (by decide) c.scale) c.wide
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · exact separated (c.left x hx) (c.left y hy) (h₀.trans (c.low y hy))
      (hd.trans (c.low y hy)) (c.sparse y hy) h
  · exact (hxy (Prod.ext ((c.left x hx).unique_row (h.symm ▸ c.left y hy)) h)).elim
  rw [span_swap]
  exact separated (c.left y hy) (c.left x hx) (h₀.trans (c.low x hx))
    (hd.trans (c.low x hx)) (c.sparse x hx) h

theorem upper_value : t ≤ 2^(2*K*M) := by
  obtain ⟨x,hx⟩ := c.member
  rw [← (c.left x hx).1.2.2]
  apply (Nat.choose_le_pow _ _).trans
  apply (Nat.pow_le_pow_left (c.small x hx) x.2).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left K (c.twice hx)).trans_eq (by ring))

theorem count : S.card ≤ K^2 := by
  obtain ⟨hd,h₁,h₂⟩ := length c.kpos c.wide
  obtain ⟨R,hr,hR,hn,hn'⟩ := quotient c.mpos c.large c.limit
  have hD : 2*(M/K) ≤ M :=
    (Nat.mul_le_mul_right _ (Nat.le_trans (by decide) c.scale)).trans h₁
  have b : Box S t (M/K) (M+3*(M/K)) R := by
    refine ⟨hd,c.pos,hr,c.left,?_,fun x hx y hy hxy => c.far hx hy hxy hD,?_⟩
    · intro x hx
      have hp : x.2 ≤ M+2*(M/K) := by
        apply Nat.le_of_mul_le_mul_left _ c.kpos
        apply (c.high x hx).trans
        rw [Nat.mul_add]
        exact Nat.add_le_add_left (h₂.trans_eq (by ring)) _
      omega
    intro x hx y hy
    exact estimate c.kpos c.mpos c.large h₁ h₂ hn' (c.close_span hx hy)
  obtain ⟨x,hx⟩ := c.member
  exact crowded b (Nat.le_trans (by decide) c.scale) h₁ h₂ hR c.upper_value
    (value_lower (c.left x hx) (c.low x hx) (c.twice hx) hr (hn.trans (c.row x hx)))

end Cell

end Singmaster.Overlap
