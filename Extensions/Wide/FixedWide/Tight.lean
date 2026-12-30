module

public import Wide.FixedWide.Slides

/-!
# Joint control of the short row and its upper Witt slot

Every low summand is a product of a row polynomial with at most one
translated contact polynomial. Tracking this extra degree through
linear combinations ensures the digit substitution fits the low cutoff.
-/

@[expose] public section

namespace Singmaster.Pair.Second

open MvPolynomial Contact Graph Slot Contact.Elimination

section
variable {K : Type*} [Field K] {p m n A B D E U V : ℕ} {F G : Jet K}

def Tight (p m n A B : ℕ) (F : Jet K) : Prop :=
  Controlled p m n A B F ∧
  ∀ i ∈ F.support, i (.inl x)*n + (i (.inl y)+p*i (.inl w))*m ≤ A*p*m*n

namespace Tight

theorem mono (h : Tight p m n A B F) (ha : A ≤ U) (hb : B ≤ V) :
    Tight p m n U V F :=
  ⟨h.1.mono ha hb,fun i hi =>
    (h.2 i hi).trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_right m
      (Nat.mul_le_mul_right p ha)))⟩

theorem plus (h : Tight p m n A B F) (h' : Tight p m n A B G) :
    Tight p m n A B (F+G) :=
  ⟨h.1.plus h'.1, fun i hi => (Finset.mem_union.mp (support_add hi)).elim (h.2 i) (h'.2 i)⟩

theorem times (h : Tight p m n A B F) (h' : Tight p m n U V G) :
    Tight p m n (A+U) (B+V) (F*G) := by
  refine ⟨h.1.times h'.1,?_⟩
  intro i hi
  obtain ⟨j,hj,k,hk,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hi)
  simp only [Finsupp.add_apply]
  linarith only [h.2 j hj, h'.2 k hk]

theorem bases (h : Controlled p m n A 0 F) : Tight p m n A 0 F := by
  refine ⟨h,?_⟩
  intro i hi
  have hz := (monomial_le_degreeOf (.inl w) hi).trans
    (Size.side h (.inl w) (by decide) (by decide))
  rw [Nat.zero_mul] at hz
  simpa only [Nat.eq_zero_of_le_zero hz,Nat.mul_zero,Nat.add_zero] using Size.row h i hi

theorem zero : Tight p m n A B (0 : Jet K) :=
  ⟨Controlled.zero, by simp⟩

theorem scalar (h : Tight p m n A B F) (k : K) : Tight p m n A B (C k * F) := by
  simpa using (bases (Controlled.const p m n k)).times h

theorem vFirst (p m n b : ℕ) :
    Tight p m n 0 b ((v₁ p : Jet K)^b) := by
  refine ⟨Controlled.vFirst _ _ _ _,?_⟩
  intro i hi
  have e : i = Finsupp.single (.inr x) (p*b) := by
    rwa [v₁, ← pow_mul, support_X_pow, Finset.mem_singleton] at hi
  simp [e]

theorem insert {f : Poly K} (h : Bounds p m n f) :
    Tight p m n 375 3199 (rename Sum.inl f) := by
  refine ⟨Controlled.insert (Elimination.Control.of_bounds h),?_⟩
  intro i hi
  rw [support_rename_of_injective Sum.inl_injective] at hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  simp only [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  exact le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right n (Nat.le_add_right (j x) (p*j z))) _) (h j hj).2.2

end Tight

end

section
variable {K : Type*} [Field K] {p m n B D : ℕ} [Fact p.Prime] [CharP K p]
    {φ : Jet K →+* K}

def Paired (p m n D U : ℕ) [Fact p.Prime] [CharP K p] (Fa Fb : Jet K) : Prop :=
  Tight p m n (D+376) U Fa ∧ Controlled p m n U U Fb ∧
    (q₁ p m)^(D+382) ∣ Fb ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R),
      OnGraph p m n ψ → ψ Fa = ψ Fb

def Succeeds (p m n D U : ℕ) [Fact p.Prime] [CharP K p] (φ : Jet K →+* K) : Prop :=
  ∃ a b : Jet K, Paired p m n D U a b ∧ φ a ≠ 0

def Part (p m n B D : ℕ) [Fact p.Prime] [CharP K p]
    (φ : Jet K →+* K) (T : Jet K) : Prop :=
  Succeeds p m n D (pairBudget B D) φ ∨
  ∃ A L : Jet K, Tight p m n (D+376) 3199 A ∧
    Controlled p m n (2+B+B+200000) (B+100000) L ∧ φ A = 0 ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^ (B+7164) * T) =
      ψ (v₁ p ^ (B+7164) * A + q₁ p m ^ (D+382) * L)

namespace Part

theorem zero : Part p m n B D φ 0 :=
  Or.inr ⟨0, 0, Tight.zero, Controlled.zero, map_zero _, by intros; simp⟩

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
    (hf : Tight p m n 375 3199 F)
    (hl : Controlled p m n 200000 100000 L)
    (he : ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^7164 * F) = ψ (q₁ p m ^382 * L)) :
    Part p m n B D φ (T*F) := by
  by_cases hv : φ F = 0
  · obtain ⟨A,C,hA,hC,hg⟩ := ht
    refine Or.inr ⟨A*F,C*L,((Tight.bases hA).times hf).mono (by omega) le_rfl,
      hC.times hl, by simp [hv], ?_⟩
    intro R _ _ ψ hψ
    have h₁ := hg ψ hψ
    have h₂ := he ψ hψ
    simp only [map_mul, map_add] at h₁ h₂
    rw [pow_add, pow_add]
    simp only [map_mul, map_add]
    exact move_term h₁ h₂
  left
  have ha := (Tight.bases (Controlled.first_power p m n D)).times ((Tight.vFirst p m n 7164).times hf)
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
  have hlow := (Tight.vFirst p m n (B+7164)).times (((Tight.bases ha').mono le_rfl (Nat.zero_le 3199)).plus hA)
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


end


section
open Singmaster.Contact Singmaster.Graph MvPolynomial

variable {K : Type*} [Field K] {τ : Type*}

private theorem avoid_scalar [Fintype K] (T : Finset τ) (φ : τ → Jet K →+* K)
    (hc : T.card < Fintype.card K) (f g : Jet K)
    (hs : ∀ t ∈ T, φ t f ≠ 0 ∨ φ t g ≠ 0) :
    ∃ c : K, ∀ t ∈ T, φ t (f + C c * g) ≠ 0 := by
  classical
  by_contra! bad
  choose t ht1 ht2 using bad
  have hinj : Function.Injective (fun x => (⟨t x, ht1 x⟩ : T)) := by
    intro x y he
    have heq : t x = t y := congrArg Subtype.val he
    by_contra hn
    have h₁ := ht2 x
    have h₂ := ht2 y
    rw [← heq] at h₂
    simp only [map_add, map_mul] at h₁ h₂
    have h₃ : φ (t x) (C x) * φ (t x) g = φ (t x) (C y) * φ (t x) g :=
      add_left_cancel (h₁.trans h₂.symm)
    have hg : φ (t x) g = 0 := by
      by_contra h
      exact hn (((φ (t x)).comp C).injective (mul_right_cancel₀ h h₃))
    rw [hg, mul_zero, add_zero] at h₁
    exact (hs _ (ht1 x)).elim (fun h => h h₁) (fun h => h hg)
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hh
  exact hc.not_ge hh

variable {p m n D U : ℕ} [Fact p.Prime] [CharP K p]

theorem Paired.zero : Paired p m n D U (0 : Jet K) 0 :=
  ⟨Tight.zero, Controlled.zero, dvd_zero _, by intros; rfl⟩

theorem Paired.combine {a b c d : Jet K} (h₁ : Paired p m n D U a b)
    (h₂ : Paired p m n D U c d) (k : K) :
    Paired p m n D U (a + C k * c) (b + C k * d) := by
  obtain ⟨ha,hb,hd,he⟩ := h₁
  obtain ⟨hc,hd',hdiv,he'⟩ := h₂
  refine ⟨ha.plus (hc.scalar k), hb.plus (hd'.scalar k),
    dvd_add hd (dvd_mul_of_dvd_right hdiv _), ?_⟩
  intro R _ _ ψ hψ
  rw [map_add, map_add, map_mul, map_mul, he ψ hψ, he' ψ hψ]

/-- Avoid all the target kernels by repeated linear combinations. -/
theorem simultaneous [Fintype K] {T : Finset τ} {φ : τ → Jet K →+* K}
    (hc : T.card < Fintype.card K)
    (hs : ∀ t ∈ T, Succeeds p m n D U (φ t)) :
    ∃ a b : Jet K, Paired p m n D U a b ∧ ∀ t ∈ T, φ t a ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 0, Paired.zero, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨a,b,hab,hf⟩ := ih
      ((Finset.card_le_card (Finset.subset_insert _ _)).trans_lt hc)
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨c,d,hcd,hg⟩ := hs i (Finset.mem_insert_self _ _)
    obtain ⟨k,hk⟩ := avoid_scalar _ φ hc a c (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr hg
      · exact Or.inl (hf j hj))
    exact ⟨_,_,hab.combine hcd k,hk⟩


end

end Singmaster.Pair.Second
