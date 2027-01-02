module
public import Resonant.ShapeDefect.Step

@[expose] public noncomputable section
namespace Corner.ShapeDefect
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (radial_curvature radial_linear radial_second curvature linear second)
variable {l : ℕ}

lemma trunc_congr {T : ℕ → Profile} (he : ∀ i < j, S i = T i) :
    trunc j S = trunc j T := by
  exact Finset.sum_congr rfl fun i hi => congrArg (term i) (he i (Finset.mem_range.mp hi))

lemma rhs_congr {T : ℕ → Profile} (he : ∀ i < j, S i = T i) (P : Revolution) :
    rhs P S j = rhs P T j := by
  have hn (k : ℕ) := trunc_congr (S := drs S k) (T := drs T k) (j := j)
    (fun i hi => congrArg (fun u => rd u k) (he i hi))
  have ha : ∀ i < j, dxs S i = dxs T i := fun i hi => congrArg tangent (he i hi)
  have hb : ∀ i < j, dxs (dxs S) i = dxs (dxs T) i := fun i hi => congrArg tangent (ha i hi)
  unfold rhs error parallel
  rw [trunc_congr he,hn,hn,trunc_congr ha,trunc_congr hb]

def Equation (v : Normal) (P : Revolution) : ℕ → (ℕ → Profile) → Profile → Prop
  | 0,_,Y => Y = lead v P
  | j+1,S,Y => ∀ p ∈ Sector P.I, act (lead v P) Y p = rhs P S (j+1) p

lemma build (hv : Calibrated v) (hf : TorusFamily P) :
    ∃ S : ℕ → Profile, (∀ i : ℕ, Growing P.I (1+(i:ℤ)) (S i)) ∧ ∀ i, Equation v P i S (S i) := by
  apply RefBuild.recursion (fun i : ℕ => Growing P.I (1+(i:ℤ))) (Equation v P)
  · rintro (_|i) S T he
    · rfl
    funext Y
    rw [Equation,Equation,rhs_congr he P]
  rintro (_|i) S hs
  · exact ⟨lead v P,by simpa using ShapeODE.leading hv hf,rfl⟩
  obtain ⟨Y,hy,he⟩ := periodic_solve hv hf (rhs_order hf (j := i+1) (S := S) hs)
  exact ⟨Y,hy.mono (by omega),he⟩

lemma base_eq (hv : Calibrated v) (hf : TorusFamily P) (hp : p ∈ Sector P.I) (s : ℝ) :
    -rd (lead v P) 2 p s + (lead v P p s)^2 = (qterm P 0 p s)^2 := by
  have ha : qterm P 0 p s = (ShapeODE.scale P p)^3*s := by
    simp only [qterm,zero_add,pow_one,(data hf hp.1 p.2).2.1,Nat.factorial_one,Nat.cast_one,
      div_one,ShapeODE.scale,inv_pow,one_div,mul_comm]
  have hs : lead v P p = fun u => ShapeODE.scale P p ^ 2 * v.lower (ShapeODE.scale P p*u) := rfl
  rw [ha,rd,hs]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hv.lower.1]
  linear_combination (ShapeODE.scale P p)^4 * hv.lower.2.1 (ShapeODE.scale P p*s)

lemma zeroth (hv : Calibrated v) (hf : TorusFamily P) (h₀ : S 0 = lead v P)
    (hp : p ∈ Sector P.I) (s : ℝ) : jet (error P S 1 1) 0 p s = 0 := by
  simp only [jet,iteratedDeriv_zero,error,Pi.mul_apply,Pi.sub_apply,trunc_zero,
    zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,drs,h₀]
  linear_combination base_eq hv hf hp s

end Corner.ShapeDefect
