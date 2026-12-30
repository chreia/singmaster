module

public import Pascal.Displacement.Auxiliary

/-!
# Integral size bounds and common ordinary index

A single scaling factor at a helper is absorbed in the square of the
modulus. Both ordinary axes have the same length and the same labels.
-/

@[expose] public section

namespace Singmaster.Displacement

variable {a b e x y q M r : ℕ}

private theorem absorb (hM : 2 ≤ M) (hq : 16 ≤ q) (hm : M ≤ q) :
    q * (2*M+2*q)^M < (M+q^2+1)^M := by
  have h₁ : q * 4^M ≤ q^M := by
    induction M, hM using Nat.le_induction with
    | base =>
      rw [sq q]
      exact Nat.mul_le_mul_left _ hq
    | succ k _ ih =>
      rw [pow_succ,pow_succ,← Nat.mul_assoc]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  calc
    _ ≤ q*(4*q)^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = q*4^M*q^M := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ q^M*q^M := Nat.mul_le_mul_right _ h₁
    _ = (q^2)^M := by rw [← mul_pow,sq]
    _ < _ := Nat.pow_lt_pow_left (by omega) (by omega)

theorem auxiliary_bounds (x y : ℕ) (hM : 2 ≤ a+b+3*e)
    (hq : 16 ≤ q) (hm : a+b+3*e ≤ q) (i : Fin (e+1) × Fin (e+1)) :
    let G := auxiliary a b x y e q
    let M := a+b+3*e
    G.x i.1+1 ≤ M+q^2+1 ∧ G.y i.2+1 ≤ M+q^2+1 ∧
    G.u i+1 ≤ (M+q^2+1)^M ∧ G.v i+1 ≤ (M+q^2+1)^M := by
  let M := a+b+3*e
  let G := auxiliary a b x y e q
  have hp : 0 < q := by omega
  have hu : scalar q (W a b y) ≤ q := Products.positiveLift_le hp _
  have hx : G.x i.1 ≤ M+q := (auxiliary_x a b x y e hp i.1).2.1
  have hy : G.y i.2 ≤ 2*M+2*q := (auxiliary_y a b x y e hp i.2).2.1
  have hq' : 16*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hq
  have hm' : M ≤ q := hm
  have hX : (G.x i.1).descFactorial M ≤ (2*M+2*q)^M :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hY : mixed a b e (G.x i.1) (G.y i.2) ≤ (2*M+2*q)^M := by
    unfold mixed
    calc
      _ ≤ (2*M+2*q)^(a+e) * (2*M+2*q)^(b+2*e) :=
        Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
          ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [← pow_add,show a+e+(b+2*e) = M by unfold M; omega]
  change G.x i.1+1 ≤ M+q^2+1 ∧ G.y i.2+1 ≤ M+q^2+1 ∧ _
  exact ⟨by omega,by omega,
    Nat.succ_le_of_lt ((Nat.mul_le_mul hu hX).trans_lt (absorb hM hq hm)),
    Nat.succ_le_of_lt ((Nat.mul_le_mul hu hY).trans_lt (absorb hM hq hm))⟩

theorem index_div (d : ℕ) (hr : 3 ≤ r) :
    (d+2*(d/(r-2)))/r = d/(r-2) := by
  let k := d/(r-2)
  have h₁ : k*(r-2) ≤ d := Nat.div_mul_le_self d _
  have h₂ : d < (k+1)*(r-2) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ d (by omega)
  have h₃ : r-2+2 = r := by omega
  have e₁ := congrArg (fun n => k*n) h₃
  have e₂ := congrArg (fun n => (k+1)*n) h₃
  change (d+2*k)/r = k
  apply Nat.div_eq_of_lt_le
  · linarith only [h₁,e₁]
  · linarith only [h₂,e₂]

theorem index_side (d : ℕ) (hr : 3 ≤ r) :
    d+2*(d/(r-2))+(d+2*(d/(r-2)))/r = d+3*(d/(r-2)) := by
  rw [index_div d hr]
  omega

/-- Sufficient conditions for the target coordinates with a free window
parameter r. -/
structure Frame (a b x e r : ℕ) : Prop where
  large : 5 ≤ r
  long : r ≤ a+b
  positive : 0 < e
  extra : e*(r-2) ≤ a+b
  far : 4^r ≤ x
  ample : 3*(a+b) ≤ x

theorem frame_of_div (hr : 5 ≤ r) (hd : r ≤ a+b) (hf : 4^r ≤ x) (ha : 3*(a+b) ≤ x) :
    Frame a b x ((a+b)/(r-2)) r :=
  ⟨hr,hd,(Nat.div_pos (by omega) (by omega)),Nat.div_mul_le_self _ _,hf,ha⟩

theorem Frame.le (f : Frame a b x e r) : e ≤ a+b :=
  (Nat.le_mul_of_pos_right _ (show 0 < r-2 by have := f.large; omega)).trans f.extra

end Singmaster.Displacement
