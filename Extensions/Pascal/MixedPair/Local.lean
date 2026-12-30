module

public import Pascal.MixedPair.Split
public import Pascal.MixedPair.Square

/-!
# Local assembly of the pair

At each target, a nonvanishing translated derivative gives the desired
pair immediately. The other terms contribute to the two sides of a
correction identity whose low part vanishes at the target.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial
open Singmaster.Pair (Controlled)

variable {K : Type*} [Field K] {p M A B c N D : ℕ} [Fact p.Prime] [CharP K p]
    {φ : Jet K →+* K}

def Succeeds (p M A B c D U : ℕ) [Fact p.Prime] [CharP K p] (φ : Jet K →+* K) : Prop :=
  ∃ a b : Jet K, Paired p M A B c D U a b ∧ φ a ≠ 0

def Part (p M A B c N D : ℕ) [Fact p.Prime] [CharP K p]
    (φ : Jet K →+* K) (T : Jet K) : Prop :=
  Succeeds p M A B c D (pairBudget N D) φ ∨
  ∃ W₀ L : Jet K, Controlled p M M (D+376) 3199 W₀ ∧
    Controlled p M M (2+N+N+200000) (N+100000) L ∧ φ W₀ = 0 ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), Collapse.OnGraph p M A B c ψ →
      ψ (v₁ p ^ (N+7164) * T) =
      ψ (v₁ p ^ (N+7164) * W₀ + q₁ p M ^ (D+382) * L)

namespace Part

theorem zero : Part p M A B c N D φ 0 :=
  Or.inr ⟨0, 0, Controlled.zero, Controlled.zero, map_zero _, by intros; simp⟩

theorem plus {T W : Jet K} (ht : Part p M A B c N D φ T) (hw : Part p M A B c N D φ W) :
    Part p M A B c N D φ (T+W) := by
  rcases ht with hs | ⟨W₀,L,hA,hL,ha,he⟩
  · exact Or.inl hs
  rcases hw with hs | ⟨W₀',L',hA',hL',ha',he'⟩
  · exact Or.inl hs
  refine Or.inr ⟨W₀+W₀', L+L', hA.plus hA', hL.plus hL', by simp [ha, ha'], ?_⟩
  intro R _ _ ψ hψ
  rw [mul_add, map_add, he ψ hψ, he' ψ hψ, ← map_add, mul_add, mul_add, add_add_add_comm]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ s, Part p M A B c N D φ (T i)) : Part p M A B c N D φ (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem move_term {R : Type} [CommRing R] {u v P Q T W₀ C F L : R}
    (h : u*T = u*W₀ + P*C) (g : v*F = Q*L) :
    (u*v)*(T*F) = (u*v)*(W₀*F) + (P*Q)*(C*L) := by
  calc
    _ = (u*T)*(v*F) := mul_mul_mul_comm _ _ _ _
    _ = (u*W₀)*(v*F) + (P*C)*(v*F) := by rw [h, add_mul]
    _ = _ := by rw [mul_mul_mul_comm u W₀, g, mul_mul_mul_comm P C]

/-- Combine a split multiplier with a derivative and its graph replacement. -/
theorem atom {T F L : Jet K} (hu : φ (v₁ p) ≠ 0) (hq : φ (q₁ p M) ≠ 0)
    (ht : Split p M A B c N D T)
    (hf : Controlled p M M 375 3199 F)
    (hl : Controlled p M M 200000 100000 L)
    (he : ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), Collapse.OnGraph p M A B c ψ →
      ψ (v₁ p ^7164 * F) = ψ (q₁ p M ^382 * L)) :
    Part p M A B c N D φ (T*F) := by
  by_cases hv : φ F = 0
  · obtain ⟨W₀,C,hA,hC,hg⟩ := ht
    refine Or.inr ⟨W₀*F,C*L,(hA.times hf).mono (by omega) le_rfl,
      hC.times hl, by simp [hv], ?_⟩
    intro R _ _ ψ hψ
    have h₁ := hg ψ hψ
    have h₂ := he ψ hψ
    simp only [map_mul, map_add] at h₁ h₂
    rw [pow_add, pow_add]
    simp only [map_mul, map_add]
    exact move_term h₁ h₂
  left
  have ha := (Controlled.first_power p M M D).times ((Controlled.vFirst p M M 7164).times hf)
  have hb := (Controlled.first_power p M M (D+382)).times hl
  refine ⟨_, _, ⟨ha.mono (by omega) (by unfold pairBudget; omega),
    hb.mono (by unfold pairBudget; omega) (by unfold pairBudget; omega),
    dvd_mul_right _ _, ?_⟩, ?_⟩
  · intro R _ _ ψ hψ
    rw [map_mul, he ψ hψ, ← map_mul, pow_add, mul_assoc]
  · rw [map_mul, map_pow, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (pow_ne_zero _ hu) hv)

end Part

private theorem assemble {R : Type} [CommRing R] {u v P Q Y H J T W₀ L a : R}
    (h : a = Q*(H*P+J*Y) - T)
    (hc : u*T = u*W₀ + P*Q*L) (he : u*Y = v*P) :
    u*(a+W₀) = P*Q*(u*H + v*J - L) := by
  rw [h, mul_add u, mul_sub, hc]
  have ht : u*(Q*(H*P+J*Y)) = P*Q*(u*H+v*J) := by
    calc
      _ = u*(Q*(H*P)) + (u*Y)*(Q*J) := by ring
      _ = _ := by rw [he]; ring
  rw [ht]
  ring

private theorem powers {R : Type} [CommRing R] {u v q r : R} (h : u*r = v*q)
    (hD : D ≤ N) :
    u^(N+7164)*r^D = u^(N+7164-D)*v^D*q^D := by
  have H := Products.move_power (b := N+7164) (i := 0) (l := D) (D := D)
    h (by omega) (by omega)
  simpa only [pow_zero, one_mul, zero_add, Nat.sub_self, mul_one, mul_comm] using H

/-- Transfer both powers in the rectangular identity. The second axis
uses the square relation before its D-th power is taken. -/
theorem Part.finish {a H J T : Jet K} (hM : A+B = M) (hc : c+A ≤ 2*M)
    (hD : 3*D ≤ N) (hu : φ (v₁ p) ≠ 0) (ha : φ a ≠ 0)
    (ha' : Controlled p M M (D+376) 0 a)
    (hH : Controlled p M M N 0 H) (hJ : Controlled p M M N 0 J)
    (h : a = q₁ p M ^382 * (H*q₁ p M ^(2*D) + J*q₂ p (2*M) ^(2*D)) - T)
    (ht : Part p M A B c N D φ T) :
    Succeeds p M A B c D (pairBudget N D) φ := by
  rcases ht with hdone | ⟨W₀,L,hA,hL,hv,hg⟩
  · exact hdone
  obtain ⟨Z,hZ,hgraph⟩ := square_graph (K := K) p hM hc
  have hv₁ := Controlled.vFirst (K := K) p M M (N+7164)
  have hv₂ := (Controlled.vFirst (K := K) p M M (N+7164-D)).times (hZ.power D)
  have hlow := hv₁.times ((ha'.mono le_rfl (Nat.zero_le 3199)).plus hA)
  have hH' := hH.times (Controlled.first_power p M M D)
  have hmain := ((hv₁.times hH').mono (show 0+(N+D) ≤ 2+N+N+200000 by omega)
    (show N+7164+(0+0) ≤ N+100000 by omega)).plus
      ((hv₂.times hJ).mono (by omega) (by omega))
  have hhigh := (Controlled.first_power p M M (D+382)).times (hmain.minus hL)
  refine ⟨_, _, ⟨hlow.mono (by omega) (by unfold pairBudget; omega),
    hhigh.mono (by unfold pairBudget; omega) (by unfold pairBudget; omega),
    dvd_mul_right _ _, ?_⟩, ?_⟩
  · intro R _ _ ψ hψ
    rw [pow_mul (q₂ p (2*M)), two_mul, pow_add, ← mul_assoc H] at h
    have h₁ := congrArg ψ h
    have h₂ := hg ψ hψ
    have h₃ := hgraph ψ hψ
    rw [pow_add _ D 382] at h₂ ⊢
    simp only [map_mul, map_add, map_sub, map_pow] at h₁ h₂ h₃ ⊢
    exact assemble h₁ h₂ (powers (N := N) h₃ (by omega))
  · rw [map_mul, map_pow, map_add, hv, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hu) ha

end Singmaster.MixedPair
