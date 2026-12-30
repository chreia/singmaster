module

public import Schedule.TowerOverlap

/-!
# A product over all ordered pairs of representations
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

abbrev Position := ℕ × ℕ

def span (x y : Position) : ℕ := (x.1-y.1)+(y.1-x.1)

def link (t D : ℕ) (x y : Position) : ℕ :=
  if x=y then t^D else weight (span x y) D

def total (S : Finset Position) (t D : ℕ) :=
  ∏ x ∈ S, ∏ y ∈ S, link t D x y

structure Box (S : Finset Position) (t D L R : ℕ) : Prop where
  depth : 0 < D
  pos : 0 < t
  size : 0 < R
  left : ∀ x ∈ S, Left t x.1 x.2
  inside : ∀ x ∈ S, x.2 + D ≤ L
  gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ span x y
  upper : ∀ x ∈ S, ∀ y ∈ S, 4096*(span x y+D) ≤ R*D

variable {S : Finset Position} {t D L R p q i j : ℕ} {x y : Position}

theorem span_swap (x y : Position) : span x y = span y x := Nat.add_comm _ _

theorem link_swap (t D : ℕ) (x y : Position) : link t D x y = link t D y x := by
  rw [link, link, span_swap x y]
  by_cases e : x=y
  · rw [ite_eq_left e, ite_eq_left e.symm]
  rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

namespace Box

variable (h : Box S t D L R)
include h

theorem link_pos (hx : x ∈ S) (hy : y ∈ S) : 0 < link t D x y := by
  rw [link]
  split
  · exact Nat.pow_pos h.pos
  · exact weight_pos (h.gap x hx y hy ‹x ≠ y›)

theorem row_pos (hx : x ∈ S) : 0 < ∏ y ∈ S, link t D x y :=
  prod_pos (fun _ hy => h.link_pos hx hy)

theorem positive : 0 < total S t D :=
  prod_pos (fun _ hx => h.row_pos hx)

theorem link_le (hx : x ∈ S) (hy : y ∈ S) :
    link t D x y ≤ (if x=y then t^D else 1)*R^(D*D) := by
  rw [link]
  split
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos h.size)
  · rw [Nat.one_mul]
    exact weight_bound (h.upper x hx y hy) h.depth

theorem row_le (hx : x ∈ S) :
    (∏ y ∈ S, link t D x y) ≤ t^D * (R^(D*D))^S.card := by
  apply (prod_le_prod fun y hy => h.link_le hx hy).trans
  rw [prod_mul_distrib, prod_const]
  simp [hx]

theorem total_le : total S t D ≤ t^(S.card*D) * R^((S.card*D)^2) := by
  apply (prod_le_prod (s := S) (f := fun x => ∏ y ∈ S, link t D x y)
    fun _ hx => h.row_le hx).trans_eq
  rw [prod_const,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  congr 2 <;> ring

theorem link_dvd_left (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hlt : y.1 ≤ x.1) (hi : i < x.2) (hj : j < y.2)
    (h₁ : q ∣ x.1-i) (h₂ : q ∣ y.1-j) :
    q^(shared D i j) ∣ link t D x y := by
  have hg := h.gap x hx y hy hne
  rw [link,ite_eq_right hne,span,Nat.sub_eq_zero_of_le hlt,Nat.add_zero]
  rw [span,Nat.sub_eq_zero_of_le hlt,Nat.add_zero] at hg
  exact shifted (hi.le.trans (h.left x hx).1.2.1.le) (hj.le.trans (h.left y hy).1.2.1.le)
    (by omega) h₁ h₂

theorem link_dvd (hx : x ∈ S) (hy : y ∈ S) (ht : q ∣ t)
    (hi : i < x.2) (hj : j < y.2) (h₁ : q ∣ x.1-i) (h₂ : q ∣ y.1-j)
    (he : x=y → i=j) : q^(shared D i j) ∣ link t D x y := by
  by_cases hxy : x=y
  · rw [link, ite_eq_left hxy, he hxy, shared_self]
    exact pow_dvd_pow_of_dvd ht _
  rcases le_total y.1 x.1 with hlt|hlt
  · exact h.link_dvd_left hx hy hxy hlt hi hj h₁ h₂
  rw [shared_swap, link_swap]
  exact h.link_dvd_left hy hx (Ne.symm hxy) hlt hj hi h₂ h₁

theorem residues (hp : p.Prime) :
    ∃ J : Position → ℕ, ∀ x ∈ S, J x < x.2 ∧ p^(t.factorization p) ∣ x.1-J x := by
  have all (x : Position) : ∃ i, x ∈ S → i < x.2 ∧ p^(t.factorization p) ∣ x.1-i := by
    by_cases hx : x ∈ S
    · obtain ⟨hk,hn,he⟩ := (h.left x hx).1
      obtain ⟨i,hi,hd⟩ := hit_of_choose hp hk hn.le
        (e := t.factorization p) (by rw [he]; exact Nat.ordProj_dvd _ _)
      exact ⟨i,fun _ => ⟨hi,hd⟩⟩
    exact ⟨0,fun hs => (hx hs).elim⟩
  choose J hJ using all
  exact ⟨J,hJ⟩

theorem total_dvd : t^((S.card*D)^2) ∣ (total S t D)^L := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.pow_pos h.pos).ne' (Nat.pow_pos h.positive).ne').mp
  intro p hp
  obtain ⟨J,hJ⟩ := h.residues hp
  have inside (x) (hx : x ∈ S) : J x + D ≤ L :=
    (Nat.add_le_add_right (hJ x hx).1.le _).trans (h.inside x hx)
  have e := energy inside
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  apply (Nat.mul_le_mul_right _ e).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [total, Nat.factorization_prod_apply (fun x hx => (h.row_pos hx).ne'), sum_mul]
  apply sum_le_sum
  intro x hx
  rw [Nat.factorization_prod_apply (fun y hy => (h.link_pos hx hy).ne'), sum_mul]
  apply sum_le_sum
  intro y hy
  have hd := h.link_dvd hx hy (Nat.ordProj_dvd t p)
    (hJ x hx).1 (hJ y hy).1 (hJ x hx).2 (hJ y hy).2 (congrArg J)
  rw [← Nat.pow_mul, Nat.mul_comm (t.factorization p)] at hd
  exact (hp.pow_dvd_iff_le_factorization (h.link_pos hx hy).ne').mp hd

theorem bound :
    t^((S.card*D)^2) ≤ (t^(S.card*D)*R^((S.card*D)^2))^L :=
  (Nat.le_of_dvd (Nat.pow_pos h.positive) h.total_dvd).trans
    (Nat.pow_le_pow_left h.total_le _)

end Box

end Singmaster.Overlap
