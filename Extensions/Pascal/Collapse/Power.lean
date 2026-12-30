module

public import Pascal.Collapse.Evaluation

/-!
# The common product power

One first quotient is assigned to every enlarged factor and two p-th
powers to each determinant. The remaining quotient power is harmless.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M k a b i j u v : ℕ} {K : Type} [CommRing K]

def spent (p k a b : ℕ) := k*(2*p) + a + b

theorem spent_le (hk : k ≤ 200) (hab : a+b ≤ 600*p) : spent p k a b ≤ 7164*p := by
  unfold spent
  have := Nat.mul_le_mul_right (2*p) hk
  omega

theorem regroup {R : Type*} [CommRing R] (V D L N B : R) (he : spent p k a b ≤ 7164*p) :
    V^(7164*p)*(B*D^k*L^a*N^b) =
      V^(7164*p-spent p k a b) * B * (V^(2*p)*D)^k * (V*L)^a * (V*N)^b := by
  have hv : V^(7164*p) =
      V^(7164*p-spent p k a b) * (V^(2*p))^k * V^a * V^b := by
    rw [← pow_mul, Nat.mul_comm (2*p), ← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold spent at *
    omega
  rw [hv, mul_pow, mul_pow, mul_pow]
  ring

theorem component_cost {h : ℕ} (hp : 0 < p) (hm : 0 < M) (hh : h ≤ 2*M)
    (hk : k ≤ 200) (hab : a+b ≤ 600*p) (hi : i < h) (hj : j < h)
    (hu : u < 3200) (hv : v < 3200) :
    (7164*p-spent p k a b)*M + 0 + k*(p*((M+h)+(M+h)+2*M)) +
        a*(M+h) + b*(M+h) + i*1 + j*1 + u*(p*(1+M)) + v*(p*(1+M)) ≤
      100000*(p*M) := by
  have h₁ : (7164*p-spent p k a b)*M ≤ 7164*(p*M) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h₂ : k*(p*((M+h)+(M+h)+2*M)) ≤ 1600*(p*M) := by
    refine (Nat.mul_le_mul hk (Nat.mul_le_mul_left p (show (M+h)+(M+h)+2*M ≤ 8*M
      by omega))).trans ?_
    exact (show 200*(p*(8*M)) = 1600*(p*M) by ring).le
  have h₃ : a*(M+h) + b*(M+h) ≤ 1800*(p*M) := by
    rw [← Nat.add_mul]
    refine (Nat.mul_le_mul hab (show M+h ≤ 3*M by omega)).trans ?_
    exact (show 600*p*(3*M)=1800*(p*M) by ring).le
  have h₄ : u*(p*(1+M)) + v*(p*(1+M)) ≤ 12800*(p*M) := by
    rw [← Nat.add_mul]
    refine (Nat.mul_le_mul (show u+v ≤ 6400 by omega)
      (Nat.mul_le_mul_left p (show 1+M ≤ 2*M by omega))).trans ?_
    exact (show 6400*(p*(2*M)) = 12800*(p*M) by ring).le
  have h₅ : M ≤ p*M := Nat.le_mul_of_pos_left _ hp
  omega

/-- The size and vanishing estimates required of the two row images. -/
structure Images (F : Frame p M K) (h : ℕ) (L N : W p (Poly K))
    (φ : Poly K →+* Poly (Jet K)) (V : Poly (Jet K)) : Prop where
  const : ∀ x, Cut F 0 0 (φ (C x))
  data : Cut F 0 M V
  left : Cut F 1 (M+h) (V * φ L.lo)
  right : Cut F 1 (M+h) (V * φ N.lo)
  determinant : Cut F (2*p) (p*((M+h)+(M+h)+2*M)) (V^(2*p)*φ (det L N))
  x : Cut F 0 1 (φ (X Slot.x))
  y : Cut F 0 1 (φ (X Slot.y))
  z : Cut F 0 (p*(1+M)) (φ (X Slot.z))
  w : Cut F 0 (p*(1+M)) (φ (X Slot.w))

theorem Images.contact {h : ℕ} {F : Frame p M K} {L N : W p (Poly K)}
    {φ : Poly K →+* Poly (Jet K)} {V : Poly (Jet K)} {f : Poly K}
    (H : Images F h L N φ V) (hp : 0 < p) (hm : 0 < M) (hh : h ≤ 2*M)
    (hf : Built h L N f) :
    Cut F (400*p) (100000*(p*M)) (V^(7164*p)*φ f) := by
  induction hf with
  | zero =>
    rw [map_zero,mul_zero]
    exact Cut.zero _ _ _
  | add _ _ h h' =>
    rw [map_add,mul_add]
    exact h.add h'
  | term value k a b i j u v hk hab hmin hi hj hu hv =>
    simp only [map_mul,map_pow]
    rw [← mul_assoc (V^(7164*p)), ← mul_assoc (V^(7164*p)),
      ← mul_assoc (V^(7164*p)), ← mul_assoc (V^(7164*p)),
      regroup V (φ (det L N)) (φ L.lo) (φ N.lo) (φ (C value)) (spent_le hk hab)]
    have h₀ := (H.data.pow (7164*p-spent p k a b)).mul (H.const value)
    have h₁ := ((h₀.mul (H.determinant.pow k)).mul (H.left.pow a)).mul (H.right.pow b)
    have h₂ := (((h₁.mul (H.x.pow i)).mul (H.y.pow j)).mul (H.z.pow u)).mul (H.w.pow v)
    apply h₂.mono _ (component_cost hp hm hh hk hab hi hj hu hv)
    rw [Nat.mul_comm k]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    omega

end Singmaster.Collapse

