module

public import Pascal.Pair.Split

/-!
# Local assembly of the pair

At each target, a nonvanishing translated derivative gives the desired
pair immediately. The other terms contribute to the two sides of a
correction identity whose low part vanishes at the target.
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

/-- A common bound for all six auxiliary coordinates and the second
representative. It is independent of the row lengths and the prime. -/
def pairBudget (B D : ℕ) := 2*B + D + 300000

variable {K : Type*} [Field K] {p m n B D : ℕ} [Fact p.Prime] [CharP K p]
    {φ : Jet K →+* K}

def Succeeds (p m n D U : ℕ) [Fact p.Prime] [CharP K p] (φ : Jet K →+* K) : Prop :=
  ∃ a b : Jet K, Paired p m n D U a b ∧ φ a ≠ 0

def Part (p m n B D : ℕ) [Fact p.Prime] [CharP K p]
    (φ : Jet K →+* K) (T : Jet K) : Prop :=
  Succeeds p m n D (pairBudget B D) φ ∨
  ∃ A L : Jet K, Controlled p m n (D+376) 3199 A ∧
    Controlled p m n (2+B+B+200000) (B+100000) L ∧ φ A = 0 ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^ (B+7164) * T) =
      ψ (v₁ p ^ (B+7164) * A + q₁ p m ^ (D+382) * L)

namespace Part

theorem zero : Part p m n B D φ 0 :=
  Or.inr ⟨0, 0, Controlled.zero, Controlled.zero, map_zero _, by intros; simp⟩

theorem plus {T W : Jet K} (ht : Part p m n B D φ T) (hw : Part p m n B D φ W) :
    Part p m n B D φ (T+W) := by
  rcases ht with hs | ⟨A,L,hA,hL,ha,he⟩
  · exact Or.inl hs
  rcases hw with hs | ⟨A',L',hA',hL',ha',he'⟩
  · exact Or.inl hs
  refine Or.inr ⟨A+A', L+L', hA.plus hA', hL.plus hL', by simp [ha, ha'], ?_⟩
  intro R _ _ ψ hψ
  rw [mul_add, map_add, he ψ hψ, he' ψ hψ, ← map_add, mul_add, mul_add, add_add_add_comm]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ s, Part p m n B D φ (T i)) : Part p m n B D φ (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem move_term {R : Type} [CommRing R] {u v P Q T A C F L : R}
    (h : u*T = u*A + P*C) (g : v*F = Q*L) :
    (u*v)*(T*F) = (u*v)*(A*F) + (P*Q)*(C*L) := by
  calc
    _ = (u*T)*(v*F) := mul_mul_mul_comm _ _ _ _
    _ = (u*A)*(v*F) + (P*C)*(v*F) := by rw [h, add_mul]
    _ = _ := by rw [mul_mul_mul_comm u A, g, mul_mul_mul_comm P C]

/-- Combine a split multiplier with a derivative and its graph replacement. -/
theorem atom {T F L : Jet K} (hu : φ (v₁ p) ≠ 0) (hq : φ (q₁ p m) ≠ 0)
    (ht : Split p m n B D T)
    (hf : Controlled p m n 375 3199 F)
    (hl : Controlled p m n 200000 100000 L)
    (he : ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^7164 * F) = ψ (q₁ p m ^382 * L)) :
    Part p m n B D φ (T*F) := by
  by_cases hv : φ F = 0
  · obtain ⟨A,C,hA,hC,hg⟩ := ht
    refine Or.inr ⟨A*F,C*L,(hA.times hf).mono (by omega) le_rfl,
      hC.times hl, by simp [hv], ?_⟩
    intro R _ _ ψ hψ
    have h₁ := hg ψ hψ
    have h₂ := he ψ hψ
    simp only [map_mul, map_add] at h₁ h₂
    rw [pow_add, pow_add]
    simp only [map_mul, map_add]
    exact move_term h₁ h₂
  left
  have ha := (Controlled.first_power p m n D).times ((Controlled.vFirst p m n 7164).times hf)
  have hb := (Controlled.first_power p m n (D+382)).times hl
  refine ⟨_, _, ⟨ha.mono (by omega) (by unfold pairBudget; omega),
    hb.mono (by unfold pairBudget; omega) (by unfold pairBudget; omega),
    dvd_mul_right _ _, ?_⟩, ?_⟩
  · intro R _ _ ψ hψ
    rw [map_mul, he ψ hψ, ← map_mul, pow_add, mul_assoc]
  · rw [map_mul, map_pow, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (pow_ne_zero _ hu) hv)

end Part

private theorem assemble {R : Type} [CommRing R] {u v P Q Y H J T A L a : R}
    (h : a = Q*(H*P+J*Y) - T)
    (hc : u*T = u*A + P*Q*L) (he : u*Y = v*P) :
    u*(a+A) = P*Q*(u*H + v*J - L) := by
  rw [h, mul_add u, mul_sub, hc]
  have ht : u*(Q*(H*P+J*Y)) = P*Q*(u*H+v*J) := by
    calc
      _ = u*(Q*(H*P)) + (u*Y)*(Q*J) := by ring
      _ = _ := by rw [he]; ring
  rw [ht]
  ring

private theorem powers {R : Type} [CommRing R] {u v q r : R} (h : u*r = v*q)
    (hD : D ≤ B) :
    u^(B+7164)*r^D = u^(B+7164-D)*v^D*q^D := by
  have H := Products.move_power (b := B+7164) (i := 0) (l := D) (D := D)
    h (by omega) (by omega)
  simpa only [pow_zero, one_mul, zero_add, Nat.sub_self, mul_one, mul_comm] using H

/-- The assembled pair at a single target, with the full saving of six
in the row budget. -/
theorem Part.finish {a H J T : Jet K} (hD : D ≤ B)
    (hu : φ (v₁ p) ≠ 0) (ha : φ a ≠ 0)
    (ha' : Controlled p m n (D+376) 0 a)
    (hH : Controlled p m n B 0 H) (hJ : Controlled p m n B 0 J)
    (h : a = q₁ p m ^382 * (H*q₁ p m ^D + J*q₂ p n ^D) - T)
    (ht : Part p m n B D φ T) :
    Succeeds p m n D (pairBudget B D) φ := by
  rcases ht with hdone | ⟨A,L,hA,hL,hv,hg⟩
  · exact hdone
  have hv₁ := Controlled.vFirst (K := K) p m n (B+7164)
  have hv₂ := (Controlled.vFirst (K := K) p m n (B+7164-D)).times
    (Controlled.vSecond p m n D)
  have hlow := hv₁.times ((ha'.mono le_rfl (Nat.zero_le 3199)).plus hA)
  have hmain := ((hv₁.times hH).mono (show 0+B ≤ 2+B+B+200000 by omega)
    (show B+7164+0 ≤ B+100000 by omega)).plus
      ((hv₂.times hJ).mono (by omega) (by omega))
  have hhigh := (Controlled.first_power p m n (D+382)).times (hmain.minus hL)
  refine ⟨_, _, ⟨hlow.mono (by omega) (by unfold pairBudget; omega),
    hhigh.mono (by unfold pairBudget; omega) (by unfold pairBudget; omega),
    dvd_mul_right _ _, ?_⟩, ?_⟩
  · intro R _ _ ψ hψ
    have h₁ := congrArg ψ h
    have h₂ := hg ψ hψ
    have h₃ := hψ.cross
    rw [pow_add _ D 382] at h₂ ⊢
    simp only [map_mul, map_add, map_sub, map_pow] at h₁ h₂ h₃ ⊢
    exact assemble h₁ h₂ (powers h₃ hD)
  · rw [map_mul, map_pow, map_add, hv, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hu) ha

end Singmaster.Pair
