module

public import Pascal.Displacement.Rows

/-!
# The target grid of mixed products

Each enlarged interval includes the original interval. The two quotient
coordinates therefore consist of exactly three times the excess length
in extra factors.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

variable {a b e x y : ℕ}

def target (a b x y e : ℕ) : Rows e where
  x i := y+(a+b)+i.val
  y j := x+y+(a+b)+e+j.val
  u i := V (W a b y) (a+b+3*e) (y+(a+b)+i.1.val)
  v i := mixed a b e (y+(a+b)+i.1.val) (x+y+(a+b)+e+i.2.val) / W a b y

private theorem enlarge {n d f s H : ℕ} (hs : s ≤ f) (hn : n+s ≤ H) :
    ∃ u : ℕ, (n+s).descFactorial (d+f) = n.descFactorial d * u ∧ u ≤ H^f := by
  refine ⟨(n-d).descFactorial (f-s) * (n+s).descFactorial s,?_,?_⟩
  · rw [← Nat.descFactorial_mul_descFactorial (n:=n+s) (k:=s) (m:=d+f) (by omega),
      Nat.add_sub_cancel,show d+f-s = d+(f-s) by omega,
      ← Nat.descFactorial_mul_descFactorial (n:=n) (k:=d) (m:=d+(f-s)) (by omega),
      Nat.add_sub_cancel_left]
    ac_rfl
  · have h₁ : (n-d).descFactorial (f-s) ≤ H^(f-s) :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have h₂ : (n+s).descFactorial s ≤ H^s :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hs])

theorem target_u (a b x y e : ℕ) (i : Fin (e+1) × Fin (e+1)) :
    let F := target a b x y e
    (F.x i.1).descFactorial (a+b+3*e) = W a b y * F.u i ∧
      F.u i ≤ (x+y+(a+b)+2*e)^(3*e) := by
  obtain ⟨u,hu,hU⟩ := enlarge (n:=y+(a+b)) (d:=a+b) (f:=3*e) (s:=i.1.val)
    (H:=x+y+(a+b)+2*e) (by omega) (by omega)
  change (y+(a+b)+i.1.val).descFactorial (a+b+3*e) = W a b y * u at hu
  have he : (target a b x y e).u i = u := by
    change (y+(a+b)+i.1.val).descFactorial (a+b+3*e) / W a b y = u
    rw [hu,Nat.mul_div_cancel_left _ (W_pos _ _ _)]
  exact ⟨hu.trans (congrArg (W a b y * ·) he.symm),he.le.trans hU⟩

theorem target_v (h : Directions.Shift a b x y) (i : Fin (e+1) × Fin (e+1)) :
    let F := target a b x y e
    mixed a b e (F.x i.1) (F.y i.2) = W a b y * F.v i ∧
      F.v i ≤ (x+y+(a+b)+2*e)^(3*e) := by
  let H := x+y+(a+b)+2*e
  obtain ⟨u,hu,hU⟩ := enlarge (n:=x+y+a) (d:=a) (f:=e) (s:=i.2.val)
    (H:=H) (by omega) (by unfold H; omega)
  obtain ⟨v,hv,hV⟩ := enlarge (n:=x) (d:=b) (f:=2*e) (s:=e+i.2.val-i.1.val)
    (H:=H) (by omega) (by unfold H; omega)
  let F := target a b x y e
  have h₁ : F.y i.2-(b+e) = x+y+a+i.2.val := by
    change x+y+(a+b)+e+i.2.val-(b+e) = _
    omega
  have h₂ : F.y i.2-F.x i.1 = x+(e+i.2.val-i.1.val) := by
    change x+y+(a+b)+e+i.2.val-(y+(a+b)+i.1.val) = _
    omega
  have he : mixed a b e (F.x i.1) (F.y i.2) = W a b y * (u*v) := by
    rw [mixed,h₁,h₂,hu,hv,W_eq h]
    ac_rfl
  have hc : F.v i = u*v := by
    change mixed a b e (F.x i.1) (F.y i.2) / W a b y = u*v
    rw [he,Nat.mul_div_cancel_left _ (W_pos _ _ _)]
  exact ⟨he.trans (congrArg (W a b y * ·) hc.symm),
    hc.le.trans ((Nat.mul_le_mul hU hV).trans_eq (by rw [← pow_add,show e+2*e=3*e by omega]))⟩

theorem target_dvd (a b x y e : ℕ) (i : Fin (e+1)) :
    (W a b y : ℤ) ∣ P (a+b+3*e) ((ordinary ℤ (target a b x y e)).x i) := by
  change (W a b y : ℤ) ∣ P _ ((target a b x y e).x i : ℤ)
  rw [P_natCast,(target_u a b x y e (i,0)).1,Nat.cast_mul]
  exact dvd_mul_right _ _

theorem target_valid (h : Directions.Shift a b x y) (he : e ≤ a+b) (hx : 3*(a+b) ≤ x) :
    Valid a b e (target a b x y e) := by
  let F := target a b x y e
  have hy := h.range.2
  have h₁ (i : Fin (e+1)) : a+b+3*e ≤ F.x i := by
    change _ ≤ y+(a+b)+i.val
    omega
  have h₂ (j : Fin (e+1)) : b+e+(a+e) ≤ F.y j := by
    change _ ≤ x+y+(a+b)+e+j.val
    omega
  have h₃ (i j : Fin (e+1)) : F.x i+(b+2*e) ≤ F.y j := by
    change y+(a+b)+i.val+(b+2*e) ≤ x+y+(a+b)+e+j.val
    omega
  refine ⟨fun i j hij => Fin.ext (Nat.add_left_cancel hij),
    fun i j hij => Fin.ext (Nat.add_left_cancel hij),h₁,h₂,h₃,?_,?_,?_⟩
  · intro i
    have hp := Nat.descFactorial_pos.mpr (h₁ i.1)
    rw [(target_u a b x y e i).1] at hp
    exact Nat.pos_of_mul_pos_left hp
  · intro i
    have := h₂ i.2
    have := h₃ i.1 i.2
    have hp : 0 < mixed a b e (F.x i.1) (F.y i.2) :=
      Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.descFactorial_pos.mpr (by omega))
    rw [(target_v h i).1] at hp
    exact Nat.pos_of_mul_pos_left hp
  · intro i
    rw [(target_v h i).1,(target_u a b x y e i).1]
    ac_rfl

theorem target_bounds (h : Directions.Shift a b x y) (he : e ≤ a+b) (hx : 3*(a+b) ≤ x)
    (hp : 0 < e) (i : Fin (e+1) × Fin (e+1)) :
    let F := target a b x y e
    F.x i.1+1 ≤ 4*y ∧ F.y i.2+1 ≤ 4*y ∧ F.u i+1 ≤ (4*y)^(3*e) ∧
      F.v i+1 ≤ (4*y)^(3*e) := by
  have hy := h.range.2
  have hu : (x+y+(a+b)+2*e)^(3*e) < (4*y)^(3*e) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  refine ⟨?_,?_,Nat.succ_le_of_lt ((target_u a b x y e i).2.trans_lt hu),
    Nat.succ_le_of_lt ((target_v h i).2.trans_lt hu)⟩
  · change y+(a+b)+i.1.val+1 ≤ _
    omega
  · change x+y+(a+b)+e+i.2.val+1 ≤ _
    omega

end Singmaster.Displacement
