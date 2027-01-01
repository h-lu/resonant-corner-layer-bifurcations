module
public import Resonant.NormalODE.Gain

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {Q : X → Line}

/-- A finite number of line derivatives, still with all parameter derivatives. -/
def Through (O : Set X) (m : ℤ) (F : X → Line) (l : ℕ) :=
  ∀ j ≤ l, Bound O (m-(j:ℕ)) (rd F j)

lemma Through.bound (h : Through O m F l) : Bound O m F := by
  simpa [rd_zero] using h 0 (Nat.zero_le l)

lemma Through.down (h : Through O m F (l+1)) : Through O m F l :=
  fun j hj => h j (by omega)

lemma Through.minus (h : Through O m F l) (g : Through O m G l) (ho : IsOpen O) :
    Through O m (F-G) l := by
  intro j hj
  refine ((h j hj).minus (g j hj) ho).congr ho (fun x hx => ?_)
  ext s
  exact iteratedDeriv_sub ((h.bound.reg.slice hx).contDiffAt.of_le (by simp))
    ((g.bound.reg.slice hx).contDiffAt.of_le (by simp))

lemma Through.mul (h : Through O m F l) (g : Through O n G l) (ho : IsOpen O) :
    Through O (m+n) (F*G) l := by
  intro j hj σ hσ
  let u := fun i => coeff (fun _ : X => (j.choose i : ℝ)) * (rd F i * rd G (j-i))
  have hh (i : ℕ) (hi : i ∈ Finset.range (j+1)) : Order O σ (m+n-j) (u i) := by
    have hl := Finset.mem_range.mp hi
    have he := ((h i (by omega) σ hσ).mul (g (j-i) (by omega) σ hσ) ho).by_coeff
      (p := fun _ => (j.choose i : ℝ)) (fun _ _ => contDiffAt_const) ho
    rwa [show m-(i:ℤ)+(n-((j-i:ℕ):ℤ)) = m+n-j by omega] at he
  refine (Order.sum ho hh).congr ho fun x hx => ?_
  ext t
  rw [rd,Pi.mul_apply,iteratedDeriv_mul ((h.bound.reg.slice hx).contDiffAt.of_le (by simp))
    ((g.bound.reg.slice hx).contDiffAt.of_le (by simp))]
  simp [u,Finset.sum_apply,rd,coeff,mul_assoc]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma rd_one (F : X → Line) (j : ℕ) : rd (rd F 1) j = rd F (j+1) := by
  ext
  simp [rd,iteratedDeriv_succ']

lemma Through.diff (h : Through O m F (l+1)) : Through O (m-1) (rd F 1) l := by
  intro j hj
  rw [rd_one,show m-1-j = m-((j+1:ℕ):ℤ) by omega]
  exact h _ (by omega)

lemma Both.through (h : Both O m F) (l : ℕ) : Through O m F l :=
  fun j _ σ hσ => h σ hσ j

lemma Equation.diff (he : Equation O Q F U) (hq : Reg O Q)
    (hf : Reg O F) (hu : Reg O U) :
    Equation O Q (rd F 1 - rd Q 1 * U) (rd U 1) := by
  intro x hx
  rw [rd_one,rd_succ]
  change deriv (rd U 2 x) = _
  rw [he hx,Pi.sub_apply,Pi.mul_apply]
  have h1 := (hq.slice hx).differentiable (by simp)
  have h2 := (hu.slice hx).differentiable (by simp)
  have h3 := (hf.slice hx).differentiable (by simp)
  ext t
  simp only [rd,iteratedDeriv_one,Pi.sub_apply,Pi.mul_apply]
  rw [deriv_sub ((h1 t).mul (h2 t)) (h3 t),deriv_mul (h1 t) (h2 t)]
  ring

lemma Equation.through (he : Equation O Q F U) (ho : IsOpen O)
    (hr : ∀ σ, Side σ → Rises O σ Q) (hq : Both O 1 Q)
    (hf : Through O m F l) (hu : Reg O U) (hp : Moderate O U) :
    Through O (m-1) U l := by
  induction l generalizing m F U with
  | zero =>
    rintro j hj
    have := Nat.eq_zero_of_le_zero hj
    simpa [this,rd_zero] using he.basic ho hr hq.bound hf.bound hu hp
  | succ l ih =>
    have h0 := ih he hf.down hu hp
    have hD : Bound O m (rd U 2) := by
      have hh := hq.bound.mul h0.bound ho
      rw [show 1+(m-1) = m by ring] at hh
      exact (hh.minus hf.bound ho).congr ho he
    have h1 : Moderate O (rd U 1) := by
      apply Bound.primitive (m := m) ho (hu.line 1)
      rwa [rd_one]
    have hh := ((hq.through (l+1)).diff.mul h0 ho)
    rw [show (1:ℤ)-1+(m-1) = m-1 by ring] at hh
    have h2 := ih (he.diff hq.reg hf.bound.reg hu) (hf.diff.minus hh ho) (hu.line 1) h1
    intro j hj
    cases j with
    | zero => exact h0 0 (Nat.zero_le _)
    | succ j =>
      rw [← rd_one,show m-1-((j+1:ℕ):ℤ) = m-1-1-j by omega]
      exact h2 _ (by omega)

lemma Equation.symbol (he : Equation O Q F U) (ho : IsOpen O)
    (hr : ∀ σ, Side σ → Rises O σ Q) (hq : Both O 1 Q)
    (hf : Both O m F) (hu : Reg O U) (hp : Moderate O U) : Both O (m-1) U :=
  fun σ hσ j => he.through ho hr hq (hf.through j) hu hp j le_rfl σ hσ

end Corner.NormalODE
